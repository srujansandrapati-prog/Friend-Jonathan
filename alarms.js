/* ============================================================
   JONATHAN — v3.5 ALARMS MODULE  (window.JonathanModules.alarms)
   Standalone wake-up alarms + native scheduling of alarms and
   full-screen slot reminders.

   Public API (used by index.html, tools.js, voice.js):
     load, renderAlarmsTab, bindAlarmsTab,
     renderNotificationSettingsCard, bindNotificationSettingsCard,
     getActiveCount, syncNativeSchedules, stopNativeRinging,
     snoozeAlarm, snoozeSlotReminder, scheduleTestSlotReminderIn10Seconds

   Data:
     localStorage 'jonathan_alarms_v1'     -> [{id,label,time,repeatDays,enabled,
                                               challenge,difficulty,ringtoneMediaId,...}]
     localStorage 'jonathan_notif_prefs_v1'-> { slotReminders:boolean }
   Native bridge: Capacitor plugin "JonathanAlarm" (see setup-native-alarm.js).
   On a plain browser (no native plugin) a 15-second in-page ticker is used.
   ============================================================ */
(function () {
  window.JonathanModules = window.JonathanModules || {};

  const ALARMS_KEY = 'jonathan_alarms_v1';
  const PREFS_KEY = 'jonathan_notif_prefs_v1';
  const CODES_KEY = 'jonathan_native_codes_v1';
  const WEB_SNOOZE_KEY = 'jonathan_web_snoozes_v1';
  const WEEKDAYS = ['Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat'];

  // Native request-code ranges (kept apart so they never collide)
  const RANGE = {
    alarm: 100000,
    legacy: 200000,
    slot: 300000,
    snooze: 400000,
    test: 490000
  };
  const RANGE_SIZE = { alarm: 50000, legacy: 50000, slot: 50000, snooze: 50000, test: 9000 };

  let lastCtx = null;
  let alarmsCache = [];
  let lastSyncSig = '';
  let syncRunning = null;
  const cachedRingtoneIds = new Set();
  const handledTokens = new Set();
  const webFired = new Set();
  let listenersWired = false;
  let webTickerStarted = false;

  const ui = { mode: 'list', editingId: null };

  /* ---------------- helpers ---------------- */
  function getPlugin() {
    try {
      const cap = window.Capacitor;
      if (!cap) return null;
      if (cap.Plugins && cap.Plugins.JonathanAlarm) return cap.Plugins.JonathanAlarm;
      if (typeof cap.registerPlugin === 'function' && isNative()) {
        return cap.registerPlugin('JonathanAlarm');
      }
    } catch (_) {}
    return null;
  }

  function isNative() {
    try {
      return Boolean(
        window.Capacitor &&
        typeof window.Capacitor.isNativePlatform === 'function' &&
        window.Capacitor.isNativePlatform()
      );
    } catch (_) {
      return false;
    }
  }

  function readJson(key, fallback) {
    try {
      const raw = localStorage.getItem(key);
      if (!raw) return fallback;
      const v = JSON.parse(raw);
      return v === null || v === undefined ? fallback : v;
    } catch (_) {
      return fallback;
    }
  }

  function writeJson(key, value) {
    try { localStorage.setItem(key, JSON.stringify(value)); } catch (_) {}
  }

  function esc(ctx, s) {
    const fn = ctx && ctx.escapeHtml ? ctx.escapeHtml : (v) =>
      String(v == null ? '' : v)
        .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;').replace(/'/g, '&#39;');
    return fn(s);
  }

  function p2(n) { return String(n).padStart(2, '0'); }

  function todayIso(d = new Date()) {
    return `${d.getFullYear()}-${p2(d.getMonth() + 1)}-${p2(d.getDate())}`;
  }

  function normalizeTime(t, fallback = '06:00') {
    const m = String(t || '').match(/^(\d{1,2}):(\d{2})/);
    if (!m) return fallback;
    const h = Math.min(23, Math.max(0, Number(m[1])));
    const mi = Math.min(59, Math.max(0, Number(m[2])));
    return `${p2(h)}:${p2(mi)}`;
  }

  function fmt12(time24) {
    const t = normalizeTime(time24, '');
    if (!t) return '';
    let h = Number(t.slice(0, 2));
    const period = h >= 12 ? 'PM' : 'AM';
    h = h % 12 || 12;
    return `${h}:${t.slice(3)} ${period}`;
  }

  function daysSummary(days) {
    const d = Array.isArray(days) ? days : [];
    if (d.length === 0) return 'Once';
    if (d.length === 7) return 'Every day';
    const wd = ['Mon', 'Tue', 'Wed', 'Thu', 'Fri'];
    if (d.length === 5 && wd.every((x) => d.includes(x))) return 'Weekdays';
    if (d.length === 2 && d.includes('Sat') && d.includes('Sun')) return 'Weekends';
    return WEEKDAYS.filter((x) => d.includes(x)).join(', ');
  }

  function cleanDays(days) {
    if (!Array.isArray(days)) return [];
    return WEEKDAYS.filter((d) => days.includes(d));
  }

  function hashStr(s) {
    let h = 5381;
    const str = String(s || '');
    for (let i = 0; i < str.length; i++) h = ((h << 5) + h + str.charCodeAt(i)) >>> 0;
    return h;
  }

  function codeFor(kind, id, used) {
    const size = RANGE_SIZE[kind];
    let off = hashStr(`${kind}:${id}`) % size;
    let code = RANGE[kind] + off;
    if (used) {
      let guard = 0;
      while (used.has(code) && guard++ < size) {
        off = (off + 1) % size;
        code = RANGE[kind] + off;
      }
      used.add(code);
    }
    return code;
  }

  // Same logic as JonathanAlarmStorage.computeNextTriggerMs (Java)
  function nextTriggerMs(timeHHMM, days, afterMs) {
    const t = normalizeTime(timeHHMM, '');
    if (!t) return -1;
    const [h, m] = t.split(':').map(Number);
    const allowed = cleanDays(days);
    const oneTime = allowed.length === 0;
    for (let off = 0; off <= 8; off++) {
      const cand = new Date(afterMs);
      cand.setDate(cand.getDate() + off);
      cand.setHours(h, m, 0, 0);
      if (cand.getTime() <= afterMs) continue;
      if (oneTime || allowed.includes(WEEKDAYS[cand.getDay()])) return cand.getTime();
    }
    return -1;
  }

  function newId(ctx, prefix) {
    if (ctx && ctx.db && ctx.db.generateId) return ctx.db.generateId(prefix);
    return `${prefix}_${Date.now()}_${Math.random().toString(36).slice(2, 8)}`;
  }

  /* ---------------- storage ---------------- */
  function readAlarms() {
    const raw = readJson(ALARMS_KEY, []);
    if (!Array.isArray(raw)) return [];
    return raw
      .filter((a) => a && typeof a === 'object' && a.id)
      .map((a) => ({
        ...a,
        label: String(a.label || 'Alarm'),
        time: normalizeTime(a.time, '06:00'),
        repeatDays: cleanDays(a.repeatDays),
        enabled: a.enabled !== false,
        challenge: ['math', 'verse', 'shake'].includes(a.challenge) ? a.challenge : 'math',
        difficulty: ['easy', 'medium', 'hard'].includes(a.difficulty) ? a.difficulty : 'medium',
        ringtoneMediaId: a.ringtoneMediaId || ''
      }));
  }

  function saveAlarms(list) {
    alarmsCache = list;
    writeJson(ALARMS_KEY, list);
  }

  function readPrefs() {
    const p = readJson(PREFS_KEY, {});
    return { slotReminders: p && p.slotReminders === false ? false : true };
  }

  function writePrefs(p) { writeJson(PREFS_KEY, p); }

  function getDefaultRingtone() {
    try {
      return window.JonathanModules?.tools?.getDefaultRingtoneId?.() || '';
    } catch (_) {
      return '';
    }
  }

  /* ---------------- ringtone caching to native ---------------- */
  function blobToBase64(blob) {
    return new Promise((resolve, reject) => {
      const r = new FileReader();
      r.onload = () => {
        const s = String(r.result || '');
        const i = s.indexOf(',');
        resolve(i >= 0 ? s.slice(i + 1) : '');
      };
      r.onerror = () => reject(r.error || new Error('read failed'));
      r.readAsDataURL(blob);
    });
  }

  function guessExt(item) {
    const mime = String(item?.mimeType || item?.blob?.type || '').toLowerCase();
    const map = {
      'audio/mpeg': 'mp3', 'audio/mp3': 'mp3', 'audio/mp4': 'm4a', 'audio/x-m4a': 'm4a',
      'audio/aac': 'aac', 'audio/ogg': 'ogg', 'audio/wav': 'wav', 'audio/x-wav': 'wav',
      'audio/webm': 'webm', 'audio/flac': 'flac', 'audio/opus': 'opus'
    };
    if (map[mime]) return map[mime];
    const m = String(item?.fileName || item?.title || '').match(/\.([a-z0-9]{2,5})$/i);
    return m ? m[1].toLowerCase() : 'mp3';
  }

  async function ensureRingtonesCached(ids, ctx, force) {
    const plugin = getPlugin();
    if (!plugin || typeof plugin.cacheRingtoneFile !== 'function' || !ctx?.db) return;
    for (const id of ids) {
      if (!id || (!force && cachedRingtoneIds.has(id))) continue;
      try {
        const item = await ctx.db.getById(ctx.STORES.MEDIA_LIBRARY, id);
        if (!item || !item.blob) continue;
        if ((item.size || item.blob.size || 0) > 12 * 1024 * 1024) continue;
        const base64 = await blobToBase64(item.blob);
        if (!base64) continue;
        await plugin.cacheRingtoneFile({ id, base64, ext: guessExt(item) });
        cachedRingtoneIds.add(id);
      } catch (_) {}
    }
  }

  /* ---------------- building the desired native schedule ---------------- */
  function buildDesiredSpecs(ctx) {
    const specs = [];
    const used = new Set();
    const prefs = readPrefs();
    const defRing = getDefaultRingtone();
    const now = Date.now();
    let alarms = readAlarms();
    let alarmsChanged = false;

    // Auto-disable one-time alarms that already fired while the app was closed
    alarms = alarms.map((a) => {
      if (a.enabled && a.repeatDays.length === 0 && a.scheduledAtMs && a.scheduledAtMs < now - 30000) {
        alarmsChanged = true;
        const { scheduledAtMs, ...rest } = a;
        return { ...rest, enabled: false, updatedAt: new Date().toISOString() };
      }
      return a;
    });

    alarms
      .slice()
      .sort((x, y) => String(x.id).localeCompare(String(y.id)))
      .forEach((a) => {
        if (!a.enabled) return;
        const trig = nextTriggerMs(a.time, a.repeatDays, now + 2000);
        if (trig < 0) return;
        if (a.repeatDays.length === 0 && a.scheduledAtMs !== trig) {
          const idx = alarms.findIndex((z) => z.id === a.id);
          if (idx >= 0 && (!alarms[idx].scheduledAtMs || alarms[idx].scheduledAtMs < now)) {
            alarms[idx] = { ...alarms[idx], scheduledAtMs: trig };
            alarmsChanged = true;
          }
        }
        const finalTrig = a.repeatDays.length === 0 && a.scheduledAtMs && a.scheduledAtMs > now
          ? a.scheduledAtMs : trig;
        specs.push({
          kind: 'alarm',
          requestCode: codeFor('alarm', a.id, used),
          triggerAtMs: finalTrig,
          mode: 'alarm',
          id: a.id,
          label: a.label,
          challenge: a.challenge,
          difficulty: a.difficulty,
          ringtoneMediaId: a.ringtoneMediaId || defRing || '',
          slotNotes: '',
          slotTime: fmt12(a.time),
          soundType: 'alarm',
          timeHHMM: a.time,
          repeatDaysCsv: a.repeatDays.join(',')
        });
      });

    const slots = Array.isArray(ctx?.slots) ? ctx.slots : [];
    slots
      .slice()
      .sort((x, y) => String(x.id).localeCompare(String(y.id)))
      .forEach((s) => {
        if (!s || !s.id || !s.startTime) return;
        const days = cleanDays(s.repeatDays);
        const csv = (days.length ? days : WEEKDAYS).join(',');
        if (s.flags?.fullScreenReminder && prefs.slotReminders) {
          const trig = nextTriggerMs(s.startTime, days.length ? days : WEEKDAYS, now + 2000);
          if (trig > 0) {
            const soundType = s.reminderConfig?.soundType || 'ringtone';
            specs.push({
              kind: 'slot',
              requestCode: codeFor('slot', s.id, used),
              triggerAtMs: trig,
              mode: 'slot_reminder',
              id: s.id,
              label: s.name || 'Routine Slot',
              challenge: 'math',
              difficulty: 'medium',
              ringtoneMediaId: soundType === 'silent' ? '' : (s.reminderConfig?.ringtoneMediaId || ''),
              slotNotes: s.notes || '',
              slotTime: fmt12(s.startTime),
              soundType,
              timeHHMM: normalizeTime(s.startTime),
              repeatDaysCsv: csv
            });
          }
        }
        if (s.flags?.alarm) {
          const trig = nextTriggerMs(s.startTime, days.length ? days : WEEKDAYS, now + 2000);
          if (trig > 0) {
            specs.push({
              kind: 'legacy',
              requestCode: codeFor('legacy', s.id, used),
              triggerAtMs: trig,
              mode: 'alarm',
              id: s.id,
              label: s.name || 'Wake Up',
              challenge: s.alarmConfig?.challenge || 'math',
              difficulty: s.alarmConfig?.difficulty || 'medium',
              ringtoneMediaId: s.alarmConfig?.ringtoneMediaId || defRing || '',
              slotNotes: '',
              slotTime: fmt12(s.startTime),
              soundType: 'alarm',
              timeHHMM: normalizeTime(s.startTime),
              repeatDaysCsv: csv
            });
          }
        }
      });

    if (alarmsChanged) saveAlarms(alarms);
    else alarmsCache = alarms;
    return specs;
  }

  /* ---------------- native sync ---------------- */
  async function syncNativeSchedules(ctx, opts) {
    const options = opts || {};
    const c = ctx || lastCtx;
    if (c) lastCtx = c;
    if (!c) return false;
    if (syncRunning) {
      try { await syncRunning; } catch (_) {}
    }
    const run = (async () => {
      const specs = buildDesiredSpecs(c);
      const plugin = isNative() ? getPlugin() : null;
      const sig = JSON.stringify(specs.map((s) => [s.requestCode, s.triggerAtMs, s.label, s.ringtoneMediaId, s.soundType, s.slotNotes, s.challenge, s.difficulty, s.repeatDaysCsv]));
      if (!options.force && sig === lastSyncSig) return true;
      if (!plugin || typeof plugin.scheduleAlarm !== 'function') {
        lastSyncSig = sig;
        return false; // web: the in-page ticker handles ringing
      }

      const ringIds = new Set(specs.map((s) => s.ringtoneMediaId).filter(Boolean));
      await ensureRingtonesCached(ringIds, c, Boolean(options.force));

      const prevCodes = readJson(CODES_KEY, []);
      const newCodes = [];
      let allOk = true;
      for (const s of specs) {
        try {
          await plugin.scheduleAlarm({
            requestCode: s.requestCode,
            triggerAtMs: s.triggerAtMs,
            mode: s.mode,
            id: s.id,
            label: s.label,
            challenge: s.challenge,
            difficulty: s.difficulty,
            ringtoneMediaId: s.ringtoneMediaId,
            slotNotes: s.slotNotes,
            slotTime: s.slotTime,
            soundType: s.soundType,
            timeHHMM: s.timeHHMM,
            repeatDaysCsv: s.repeatDaysCsv
          });
          newCodes.push(s.requestCode);
        } catch (_) {
          allOk = false;
        }
      }
      if (Array.isArray(prevCodes) && typeof plugin.cancelAlarm === 'function') {
        for (const code of prevCodes) {
          if (!newCodes.includes(code)) {
            try { await plugin.cancelAlarm({ requestCode: code }); } catch (_) {}
          }
        }
      }
      writeJson(CODES_KEY, newCodes);
      // only remember the signature if everything scheduled, so failures retry next time
      lastSyncSig = allOk ? sig : '';
      return allOk;
    })();
    syncRunning = run;
    try {
      return await run;
    } finally {
      if (syncRunning === run) syncRunning = null;
    }
  }

  /* ---------------- ringing / stopping ---------------- */
  async function stopNativeRinging() {
    const plugin = getPlugin();
    if (plugin && typeof plugin.stopRinging === 'function') {
      try { await plugin.stopRinging(); } catch (_) {}
    }
    return true;
  }

  function dispatchRing(payload, ctx, isNativeRinging) {
    const c = ctx || lastCtx;
    const tools = window.JonathanModules?.tools;
    if (!c || !tools || !payload) return;
    const mode = payload.mode === 'slot_reminder' ? 'slot_reminder' : 'alarm';
    if (mode === 'slot_reminder') {
      tools.launchSlotReminderOverlay({
        id: payload.id || '',
        slotName: payload.label || payload.slotName || 'Routine Slot',
        slotNotes: payload.slotNotes || '',
        slotTime: payload.slotTime || '',
        soundType: payload.soundType || 'ringtone',
        ringtoneMediaId: payload.ringtoneMediaId || '',
        isNativeRinging: Boolean(isNativeRinging),
        isTest: Boolean(payload.isTest)
      }, c);
    } else {
      tools.launchAlarmChallenge({
        id: payload.id || '',
        label: payload.label || 'Morning Wake Up',
        slotName: payload.label || payload.slotName || 'Morning Wake Up',
        challenge: payload.challenge || 'math',
        difficulty: payload.difficulty || 'medium',
        ringtoneMediaId: payload.ringtoneMediaId || '',
        isNativeRinging: Boolean(isNativeRinging),
        isTest: Boolean(payload.isTest)
      }, c);
    }
  }

  function markOneTimeFired(id) {
    const list = readAlarms();
    const idx = list.findIndex((a) => a.id === id);
    if (idx < 0) return;
    if (list[idx].repeatDays.length === 0 && list[idx].enabled) {
      const { scheduledAtMs, ...rest } = list[idx];
      list[idx] = { ...rest, enabled: false, updatedAt: new Date().toISOString() };
      saveAlarms(list);
      lastSyncSig = '';
      try { if (lastCtx?.rerender) lastCtx.rerender(); } catch (_) {}
    }
  }

  function handleNativeTrigger(payload) {
    if (!payload) return;
    const token = payload.triggerToken || `${payload.id}_${payload.mode}`;
    if (handledTokens.has(token)) return;
    handledTokens.add(token);
    if (handledTokens.size > 50) handledTokens.delete(handledTokens.values().next().value);
    if (!lastCtx) {
      // module not loaded yet — retry shortly
      handledTokens.delete(token);
      setTimeout(() => handleNativeTrigger(payload), 400);
      return;
    }
    dispatchRing(payload, lastCtx, true);
    if (payload.mode !== 'slot_reminder') markOneTimeFired(payload.id);
  }

  async function checkPendingNativeAlarm() {
    const plugin = getPlugin();
    if (!plugin || typeof plugin.getPendingAlarm !== 'function') return;
    try {
      const res = await plugin.getPendingAlarm();
      if (res && res.ringing && res.alarm) handleNativeTrigger(res.alarm);
    } catch (_) {}
  }

  function wireNativeListeners() {
    if (listenersWired) return;
    const plugin = isNative() ? getPlugin() : null;
    if (!plugin) return;
    listenersWired = true;
    try {
      if (typeof plugin.addListener === 'function') {
        plugin.addListener('alarmTriggered', (payload) => handleNativeTrigger(payload));
      }
    } catch (_) {}
    document.addEventListener('visibilitychange', () => {
      if (document.visibilityState === 'visible') checkPendingNativeAlarm();
    });
  }

  /* ---------------- web fallback ticker (browser only) ---------------- */
  function readWebSnoozes() {
    const l = readJson(WEB_SNOOZE_KEY, []);
    return Array.isArray(l) ? l : [];
  }

  function webTick() {
    if (isNative() || !lastCtx) return;
    const now = new Date();
    const hhmm = `${p2(now.getHours())}:${p2(now.getMinutes())}`;
    const dayKey = WEEKDAYS[now.getDay()];
    const dateIso = todayIso(now);

    // due snoozes / test reminders
    const snoozes = readWebSnoozes();
    if (snoozes.length) {
      const due = snoozes.filter((s) => s.at <= now.getTime());
      if (due.length) {
        writeJson(WEB_SNOOZE_KEY, snoozes.filter((s) => s.at > now.getTime()));
        due.forEach((s) => dispatchRing(s.payload, lastCtx, false));
        return;
      }
    }

    for (const a of readAlarms()) {
      if (!a.enabled || a.time !== hhmm) continue;
      if (a.repeatDays.length && !a.repeatDays.includes(dayKey)) continue;
      const key = `a|${a.id}|${dateIso}|${hhmm}`;
      if (webFired.has(key)) continue;
      webFired.add(key);
      dispatchRing({ mode: 'alarm', id: a.id, label: a.label, challenge: a.challenge, difficulty: a.difficulty, ringtoneMediaId: a.ringtoneMediaId || getDefaultRingtone() }, lastCtx, false);
      markOneTimeFired(a.id);
      return;
    }

    if (readPrefs().slotReminders) {
      const slots = Array.isArray(lastCtx.slots) ? lastCtx.slots : [];
      for (const s of slots) {
        if (!s?.flags?.fullScreenReminder || normalizeTime(s.startTime) !== hhmm) continue;
        if (Array.isArray(s.repeatDays) && s.repeatDays.length && !s.repeatDays.includes(dayKey)) continue;
        const key = `s|${s.id}|${dateIso}|${hhmm}`;
        if (webFired.has(key)) continue;
        webFired.add(key);
        dispatchRing({
          mode: 'slot_reminder', id: s.id, label: s.name, slotNotes: s.notes || '',
          slotTime: fmt12(s.startTime), soundType: s.reminderConfig?.soundType || 'ringtone',
          ringtoneMediaId: s.reminderConfig?.ringtoneMediaId || ''
        }, lastCtx, false);
        return;
      }
    }
    if (webFired.size > 200) webFired.clear();
  }

  function startWebTicker() {
    if (webTickerStarted || isNative()) return;
    webTickerStarted = true;
    setInterval(webTick, 15000);
  }

  /* ---------------- snooze & tests ---------------- */
  async function scheduleOneShot(kind, payload, delayMs, ctx) {
    const at = Date.now() + delayMs;
    const plugin = isNative() ? getPlugin() : null;
    if (plugin && typeof plugin.scheduleAlarm === 'function') {
      const rid = payload.ringtoneMediaId || '';
      if (rid) await ensureRingtonesCached([rid], ctx || lastCtx, false);
      await plugin.scheduleAlarm({
        requestCode: codeFor(kind, `${payload.mode}:${payload.id}`),
        triggerAtMs: at,
        mode: payload.mode,
        id: payload.id || 'alarm',
        label: payload.label || '',
        challenge: payload.challenge || 'math',
        difficulty: payload.difficulty || 'medium',
        ringtoneMediaId: rid,
        slotNotes: payload.slotNotes || '',
        slotTime: payload.slotTime || '',
        soundType: payload.soundType || (payload.mode === 'slot_reminder' ? 'ringtone' : 'alarm'),
        timeHHMM: '',
        repeatDaysCsv: ''
      });
      return true;
    }
    const list = readWebSnoozes().filter((s) => !(s.payload?.id === payload.id && s.payload?.mode === payload.mode));
    list.push({ at, payload });
    writeJson(WEB_SNOOZE_KEY, list);
    startWebTicker();
    return true;
  }

  async function snoozeAlarm(config, minutes, ctx) {
    const c = ctx || lastCtx;
    const mins = Math.max(1, Number(minutes) || 5);
    const label = String(config?.label || config?.slotName || 'Alarm').replace(/ \(Snooze\)$/, '');
    try {
      await scheduleOneShot('snooze', {
        mode: 'alarm',
        id: config?.id || 'alarm',
        label: `${label} (Snooze)`,
        challenge: config?.challenge || 'math',
        difficulty: config?.difficulty || 'medium',
        ringtoneMediaId: config?.ringtoneMediaId || getDefaultRingtone()
      }, mins * 60000, c);
      if (c?.showToast) c.showToast(`😴 Snoozed for ${mins} minutes`);
    } catch (err) {
      if (c?.showToast) c.showToast('Could not snooze: ' + String(err?.message || err));
    }
  }

  async function snoozeSlotReminder(config, minutes, ctx) {
    const c = ctx || lastCtx;
    const mins = Math.max(1, Number(minutes) || 5);
    try {
      await scheduleOneShot('snooze', {
        mode: 'slot_reminder',
        id: config?.id || 'slot',
        label: config?.slotName || config?.label || 'Routine Slot',
        slotNotes: config?.slotNotes || '',
        slotTime: config?.slotTime || '',
        soundType: config?.soundType || 'ringtone',
        ringtoneMediaId: config?.ringtoneMediaId || ''
      }, mins * 60000, c);
      if (c?.showToast) c.showToast(`😴 Reminder snoozed for ${mins} minutes`);
    } catch (err) {
      if (c?.showToast) c.showToast('Could not snooze: ' + String(err?.message || err));
    }
  }

  async function scheduleTestSlotReminderIn10Seconds(slot, ctx) {
    const c = ctx || lastCtx;
    if (!slot) return;
    try {
      await scheduleOneShot('test', {
        mode: 'slot_reminder',
        id: slot.id,
        label: slot.name || 'Routine Slot',
        slotNotes: slot.notes || '',
        slotTime: fmt12(slot.startTime),
        soundType: slot.reminderConfig?.soundType || 'ringtone',
        ringtoneMediaId: slot.reminderConfig?.ringtoneMediaId || ''
      }, 10000, c);
      if (c?.showToast) {
        c.showToast(isNative()
          ? '⏳ Test reminder in 10 seconds — you can lock your phone now.'
          : '⏳ Test reminder in 10 seconds — keep this page open.');
      }
    } catch (err) {
      if (c?.showToast) c.showToast('Could not schedule test: ' + String(err?.message || err));
    }
  }

  /* ---------------- ALARMS TAB UI ---------------- */
  function ringtoneOptions(ctx, selected) {
    const tracks = window.JonathanModules?.tools?.getAvailableRingtones?.() || [];
    return tracks
      .map((t) => `<option value="${esc(ctx, t.id)}" ${selected === t.id ? 'selected' : ''}>🎵 ${esc(ctx, t.title)}</option>`)
      .join('');
  }

  function renderForm(ctx) {
    const existing = ui.editingId ? readAlarms().find((a) => a.id === ui.editingId) : null;
    const a = existing || {
      label: '', time: '06:00', repeatDays: [...WEEKDAYS],
      challenge: 'math', difficulty: 'medium', ringtoneMediaId: ''
    };
    const dayBtns = WEEKDAYS
      .map((d) => `<button type="button" class="day-check-btn ${a.repeatDays.includes(d) ? 'selected' : ''}" data-alarm-day="${d}">${d}</button>`)
      .join('');
    return `
      <section class="card">
        <div class="card-header">
          <h2 class="card-title">${existing ? '✏️ Edit Alarm' : '⏰ New Alarm'}</h2>
        </div>
        <div class="form-group">
          <label class="form-label" for="alarm-form-time">Time</label>
          <input id="alarm-form-time" class="form-input" type="time" value="${esc(ctx, a.time)}" required />
        </div>
        <div class="form-group">
          <label class="form-label" for="alarm-form-label">Label</label>
          <input id="alarm-form-label" class="form-input" type="text" maxlength="60" placeholder="Morning Wake Up" value="${esc(ctx, existing ? a.label : '')}" />
        </div>
        <div class="form-group">
          <label class="form-label">Repeat (none selected = ring once)</label>
          <div class="day-checkbox-grid">${dayBtns}</div>
        </div>
        <div class="time-grid form-group">
          <div>
            <label class="form-label" for="alarm-form-challenge">Wake-up Challenge</label>
            <select id="alarm-form-challenge" class="form-select">
              <option value="math" ${a.challenge === 'math' ? 'selected' : ''}>Math Problems</option>
              <option value="verse" ${a.challenge === 'verse' ? 'selected' : ''}>Type a Bible Verse</option>
              <option value="shake" ${a.challenge === 'shake' ? 'selected' : ''}>Shake Phone</option>
            </select>
          </div>
          <div>
            <label class="form-label" for="alarm-form-difficulty">Difficulty</label>
            <select id="alarm-form-difficulty" class="form-select">
              <option value="easy" ${a.difficulty === 'easy' ? 'selected' : ''}>Easy</option>
              <option value="medium" ${a.difficulty === 'medium' ? 'selected' : ''}>Medium</option>
              <option value="hard" ${a.difficulty === 'hard' ? 'selected' : ''}>Hard</option>
            </select>
          </div>
        </div>
        <div class="form-group">
          <label class="form-label" for="alarm-form-ringtone">🎵 Ringtone</label>
          <select id="alarm-form-ringtone" class="form-select">
            <option value="" ${!a.ringtoneMediaId ? 'selected' : ''}>Default Tone</option>
            ${ringtoneOptions(ctx, a.ringtoneMediaId)}
          </select>
        </div>
        <div class="btn-row">
          <button type="button" id="btn-alarm-form-save" class="btn btn-primary" style="flex:1;">💾 Save Alarm</button>
          <button type="button" id="btn-alarm-form-cancel" class="btn btn-soft">Cancel</button>
        </div>
      </section>
    `;
  }

  function renderAlarmsTab(ctx) {
    alarmsCache = readAlarms();
    if (ui.mode === 'form') return renderForm(ctx);

    const list = alarmsCache.slice().sort((x, y) => x.time.localeCompare(y.time));
    const rows = list
      .map((a) => `
        <div class="card" style="margin-bottom:10px;${a.enabled ? '' : 'opacity:0.65;'}" data-alarm-row="${esc(ctx, a.id)}">
          <div style="display:flex;align-items:center;justify-content:space-between;gap:10px;">
            <div style="min-width:0;">
              <div style="font-size:1.7rem;font-weight:800;color:var(--primary);line-height:1.1;">${esc(ctx, fmt12(a.time))}</div>
              <div style="font-weight:600;margin-top:2px;">${esc(ctx, a.label)}</div>
              <div class="muted" style="font-size:0.8rem;margin-top:2px;">
                ${esc(ctx, daysSummary(a.repeatDays))} • ${esc(ctx, a.challenge === 'verse' ? 'Verse' : a.challenge === 'shake' ? 'Shake' : 'Math')} (${esc(ctx, a.difficulty)})
              </div>
            </div>
            <input type="checkbox" data-alarm-toggle="${esc(ctx, a.id)}" ${a.enabled ? 'checked' : ''} aria-label="Enable alarm" style="width:24px;height:24px;accent-color:var(--accent);flex-shrink:0;" />
          </div>
          <div class="btn-row" style="margin-top:10px;">
            <button type="button" class="btn btn-soft" data-alarm-test="${esc(ctx, a.id)}">🔔 Test</button>
            <button type="button" class="btn btn-soft" data-alarm-edit="${esc(ctx, a.id)}">Edit</button>
            <button type="button" class="btn btn-danger" data-alarm-delete="${esc(ctx, a.id)}">Delete</button>
          </div>
        </div>`)
      .join('');

    return `
      <section class="card">
        <div class="card-header">
          <h2 class="card-title">⏰ Wake-up Alarms</h2>
          <button type="button" id="btn-alarm-new" class="btn btn-primary">+ New Alarm</button>
        </div>
        <p class="muted">Standalone alarms that ring even when the app is closed, with a Math, Verse or Shake challenge to switch off.</p>
      </section>
      ${rows || `
        <section class="card">
          <div class="empty-state">
            <div class="empty-icon">⏰</div>
            <div class="empty-title">No alarms yet</div>
            <p class="muted">Tap “+ New Alarm” to set your first wake-up alarm.</p>
          </div>
        </section>`}
    `;
  }

  function persistAndResync(list, ctx) {
    saveAlarms(list);
    lastSyncSig = '';
    return syncNativeSchedules(ctx, { force: true });
  }

  function bindAlarmsTab(container, ctx) {
    lastCtx = ctx || lastCtx;
    if (!container) return;

    if (ui.mode === 'form') {
      container.querySelectorAll('[data-alarm-day]').forEach((btn) => {
        btn.addEventListener('click', () => btn.classList.toggle('selected'));
      });
      container.querySelector('#btn-alarm-form-cancel')?.addEventListener('click', () => {
        ui.mode = 'list';
        ui.editingId = null;
        ctx.rerender();
      });
      container.querySelector('#btn-alarm-form-save')?.addEventListener('click', async () => {
        const time = normalizeTime(container.querySelector('#alarm-form-time')?.value, '');
        if (!time) { ctx.showToast('Please choose a time.'); return; }
        const label = (container.querySelector('#alarm-form-label')?.value || '').trim() || 'Alarm';
        const repeatDays = cleanDays(
          Array.from(container.querySelectorAll('[data-alarm-day].selected')).map((b) => b.dataset.alarmDay)
        );
        const challenge = container.querySelector('#alarm-form-challenge')?.value || 'math';
        const difficulty = container.querySelector('#alarm-form-difficulty')?.value || 'medium';
        const ringtoneMediaId = container.querySelector('#alarm-form-ringtone')?.value || '';
        const nowIso = new Date().toISOString();
        const list = readAlarms();
        const idx = ui.editingId ? list.findIndex((a) => a.id === ui.editingId) : -1;
        if (idx >= 0) {
          const { scheduledAtMs, ...rest } = list[idx];
          list[idx] = { ...rest, label, time, repeatDays, enabled: true, challenge, difficulty, ringtoneMediaId, updatedAt: nowIso };
        } else {
          list.push({ id: newId(ctx, 'alarm'), label, time, repeatDays, enabled: true, challenge, difficulty, ringtoneMediaId, createdAt: nowIso, updatedAt: nowIso });
        }
        ui.mode = 'list';
        ui.editingId = null;
        await persistAndResync(list, ctx);
        ctx.rerender();
        ctx.showToast(`⏰ Alarm set for ${fmt12(time)}`);
      });
      return;
    }

    container.querySelector('#btn-alarm-new')?.addEventListener('click', () => {
      ui.mode = 'form';
      ui.editingId = null;
      ctx.rerender();
    });

    container.querySelectorAll('[data-alarm-edit]').forEach((btn) => {
      btn.addEventListener('click', () => {
        ui.mode = 'form';
        ui.editingId = btn.dataset.alarmEdit;
        ctx.rerender();
      });
    });

    container.querySelectorAll('[data-alarm-toggle]').forEach((chk) => {
      chk.addEventListener('change', async () => {
        const list = readAlarms();
        const idx = list.findIndex((a) => a.id === chk.dataset.alarmToggle);
        if (idx < 0) return;
        const { scheduledAtMs, ...rest } = list[idx];
        list[idx] = { ...rest, enabled: chk.checked, updatedAt: new Date().toISOString() };
        await persistAndResync(list, ctx);
        ctx.rerender();
        ctx.showToast(chk.checked ? `⏰ Alarm on for ${fmt12(list[idx].time)}` : 'Alarm off');
      });
    });

    container.querySelectorAll('[data-alarm-delete]').forEach((btn) => {
      btn.addEventListener('click', async () => {
        const id = btn.dataset.alarmDelete;
        const list = readAlarms().filter((a) => a.id !== id);
        await persistAndResync(list, ctx);
        ctx.rerender();
        ctx.showToast('Alarm deleted');
      });
    });

    container.querySelectorAll('[data-alarm-test]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const a = readAlarms().find((x) => x.id === btn.dataset.alarmTest);
        if (!a) return;
        dispatchRing({
          mode: 'alarm', id: a.id, label: a.label, challenge: a.challenge,
          difficulty: a.difficulty, ringtoneMediaId: a.ringtoneMediaId || getDefaultRingtone(), isTest: true
        }, ctx, false);
      });
    });
  }

  /* ---------------- NOTIFICATION SETTINGS CARD (More → System) ---------------- */
  function renderNotificationSettingsCard(ctx) {
    const prefs = readPrefs();
    const native = isNative();
    return `
      <section class="card">
        <div class="card-header">
          <h2 class="card-title">🔔 Alarms &amp; Reminders</h2>
          <span class="badge-ok">${native ? 'Native' : 'Browser'}</span>
        </div>
        <p class="muted" style="margin-bottom:10px;">
          ${native
            ? 'Alarms and full-screen slot reminders are scheduled with Android so they ring even when Jonathan is closed.'
            : 'You are in a web browser — alarms only ring while this page stays open. Install the Android app for background alarms.'}
        </p>
        <label class="toggle-item">
          <div>
            <div class="toggle-title">📣 Full-screen slot reminders</div>
            <div class="toggle-desc">Ring and show a full-screen reminder when a routine slot starts</div>
          </div>
          <input id="chk-notif-slot-reminders" type="checkbox" ${prefs.slotReminders ? 'checked' : ''} />
        </label>
        <div id="notif-perm-status" class="muted" style="font-size:0.82rem;margin:10px 0;">${native ? 'Checking permissions…' : ''}</div>
        <div class="btn-row" style="margin-top:0;">
          ${native ? `
            <button type="button" id="btn-notif-allow" class="btn btn-primary">🔔 Allow Notifications</button>
            <button type="button" id="btn-notif-fullscreen" class="btn btn-soft">📲 Full-Screen Permission</button>` : ''}
          <button type="button" id="btn-notif-resync" class="btn btn-soft">🔄 Re-sync Alarms</button>
        </div>
      </section>
    `;
  }

  async function refreshPermissionStatus(container) {
    const el = container.querySelector('#notif-perm-status');
    if (!el || !isNative()) return;
    const parts = [];
    try {
      const ln = window.Capacitor?.Plugins?.LocalNotifications;
      if (ln?.checkPermissions) {
        const r = await ln.checkPermissions();
        parts.push(`Notifications: <strong>${r.display === 'granted' ? 'allowed ✅' : 'not allowed ⚠️'}</strong>`);
      }
    } catch (_) {}
    try {
      const plugin = getPlugin();
      if (plugin?.checkFullScreenPermission) {
        const r = await plugin.checkFullScreenPermission();
        parts.push(`Full-screen alerts: <strong>${r.granted ? 'allowed ✅' : 'not allowed ⚠️'}</strong>`);
      }
    } catch (_) {}
    if (document.body.contains(el)) el.innerHTML = parts.join(' • ') || 'Permission status unavailable.';
  }

  function bindNotificationSettingsCard(container, ctx) {
    lastCtx = ctx || lastCtx;
    if (!container) return;
    refreshPermissionStatus(container);

    container.querySelector('#chk-notif-slot-reminders')?.addEventListener('change', async (e) => {
      writePrefs({ ...readPrefs(), slotReminders: Boolean(e.target.checked) });
      lastSyncSig = '';
      await syncNativeSchedules(ctx, { force: true });
      ctx.showToast(e.target.checked ? '📣 Slot reminders on' : 'Slot reminders off');
    });

    container.querySelector('#btn-notif-allow')?.addEventListener('click', async () => {
      try {
        const ln = window.Capacitor?.Plugins?.LocalNotifications;
        if (ln?.requestPermissions) await ln.requestPermissions();
      } catch (_) {}
      refreshPermissionStatus(container);
    });

    container.querySelector('#btn-notif-fullscreen')?.addEventListener('click', async () => {
      try { await getPlugin()?.openFullScreenPermissionSettings?.(); } catch (_) {}
    });

    container.querySelector('#btn-notif-resync')?.addEventListener('click', async () => {
      const ok = await syncNativeSchedules(ctx, { force: true });
      ctx.showToast(ok ? '✅ Alarms re-synced' : isNative() ? 'Some alarms could not be scheduled' : 'Browser mode: alarms checked while page is open');
    });
  }

  /* ---------------- PUBLIC MODULE ---------------- */
  window.JonathanModules.alarms = {
    async load(ctx) {
      lastCtx = ctx || lastCtx;
      alarmsCache = readAlarms();
      wireNativeListeners();
      startWebTicker();
      try { await syncNativeSchedules(ctx); } catch (_) {}
      if (isNative()) checkPendingNativeAlarm();
    },
    renderAlarmsTab,
    bindAlarmsTab,
    renderNotificationSettingsCard,
    bindNotificationSettingsCard,
    getActiveCount() {
      return readAlarms().filter((a) => a.enabled).length;
    },
    syncNativeSchedules,
    stopNativeRinging,
    snoozeAlarm,
    snoozeSlotReminder,
    scheduleTestSlotReminderIn10Seconds
  };
})();
