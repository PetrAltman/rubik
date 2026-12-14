/* Practice: tasks for all four steps of the method, your own moves on the cube, graded hints and a sample solution. */
(function () {
  'use strict';
  const C = window.Cube;
  const D = window.Drill; // step 4: commutators
  const SD = window.StepDrill; // steps 1–3
  const S = window.HeiseSolver;
  const App = window.HeiseApp;
  const view = App.view;
  const $ = (id) => document.getElementById(id);

  const TOPICS = SD.TOPICS.concat([{ id: 'comm', label: '4 · Commutators', levels: D.LEVELS.map((l) => ({ id: l.id, label: l.label })) }]);
  const PART_LABEL = { S: 'setup', A: 'part A', B: 'part B', "A'": "A' – undo", "B'": "B' – undo", "S'": 'undo setup' };
  const PART_CLASS = { S: 'tS', A: 'tA', B: 'tB', "A'": 'tA2', "B'": 'tB2', "S'": 'tS' };
  const PART_CYCLE = ['tA', 'tB', 'tS'];
  // commutator parts have fixed colors, parts of tasks from steps 1–3 (p0, p1, …) alternate
  // a tag with the suffix #2 belongs to the second commutator (three twisted corners) and is colored the same as in the first one
  const tagClass = (t) => PART_CLASS[t.replace(/#\d+$/, '')] || PART_CYCLE[(parseInt(t.slice(1), 10) || 0) % PART_CYCLE.length];
  const tagLabel = (t) => (cur.info.tagLabels && cur.info.tagLabels[t]) || PART_LABEL[t] || '';
  const partClass = (tag) => (tag ? tagClass(tag.split('+')[0]) : '');
  const partLabel = (tag) => (tag ? tag.split('+').map(tagLabel).filter(Boolean).join(' + ') : '');
  const movesWord = (n) => (n === 1 ? '1 move' : n + ' moves');

  let active = false;
  let topic = 'comm';
  const levelOf = {}; // the task chosen last in each step
  for (const t of TOPICS) levelOf[t.id] = t.levels[0].id;
  let cur = null; // { c, info } – c is a case from the commutator pool (step 4 only)
  let cube = null; // cube state after the user's moves
  let log = []; // moves made, with adjacent moves of the same face merged: { m, tag }
  let hints = 0; // how many hints are shown
  let usedHints = false;
  let revealed = false; // the sample solution was played, the task does not count
  let counted = false;
  let solvedNow = false;
  const stats = { done: 0, clean: 0, streak: 0 };

  // The logical state changes immediately; the cube catches up through animations from the queue.
  const queue = [];
  let pumping = false;
  let epoch = 0;

  const topicDef = () => TOPICS.find((t) => t.id === topic);
  const level = () => levelOf[topic];
  const isStep = () => cur.info.kind === 'step';

  // ---------- task ----------
  function commCase(c) {
    const info = D.analyze(c);
    info.c = c;
    return info;
  }
  function newCase(given) {
    const err = $('t-error');
    err.hidden = true;
    let info = given;
    if (!info) {
      try {
        info = topic === 'comm' ? commCase(D.pick(level(), cur && cur.c)) : SD.make(level());
      } catch (ex) {
        err.textContent = ex.message;
        err.hidden = false;
        if (!cur) throw ex;
        return;
      }
    }
    cur = { c: info.c || null, info };
    cube = Uint8Array.from(info.start);
    log = [];
    hints = 0;
    usedHints = false;
    revealed = false;
    counted = false;
    solvedNow = false;
    $('t-title').textContent = info.title;
    $('t-task').textContent = info.task;
    $('t-scramble').textContent = C.algToString(info.scramble);
    $('t-real-note').textContent = info.realNote || '';
    $('t-real').open = false;
    renderHints();
    hardSet();
    aim();
  }

  // Immediately syncs the 3D cube with the logical state and drops running animations.
  function hardSet() {
    epoch++;
    queue.length = 0;
    view.finish();
    view.setFromMoves(cur.info.scramble.concat(log.map((x) => x.m)));
    applyMarks();
    renderLog();
    idle();
  }
  // Digits on stickers (commutators) and piece highlighting according to the last hint shown.
  function applyMarks() {
    const info = cur.info;
    const show = hints > 0 && info.marks.length;
    view.setMarks(show ? info.marks.map((s) => ({ home: C.HOME[s.piece], dir: C.NORMALS[s.face], n: s.n })) : null);
    let hl = null;
    for (let i = 0; i < hints; i++) if (info.hints[i].highlight) hl = info.hints[i].highlight;
    view.setHighlight(hl && hl.length ? new Set(hl.map((p) => view.cubieOfHome(C.HOME[p]))) : null);
  }
  function aim() {
    const d = [0, 0, 0];
    for (const p of cur.info.bad) for (let k = 0; k < 3; k++) d[k] += C.HOME[p][k];
    aimTo(d);
  }
  // Squares are built at the bottom and at the back, where the default view cannot see: after a hint, aim the camera at the highlighted pieces.
  function aimAtPieces(pieces) {
    const d = [0, 0, 0];
    for (const p of pieces) {
      const at = view.position(view.cubieOfHome(C.HOME[p]));
      for (let k = 0; k < 3; k++) d[k] += at[k];
    }
    aimTo(d);
  }
  function aimTo(d) {
    const len = Math.hypot(d[0], d[1], d[2]);
    if (len < 0.5) return view.resetCamera(600);
    // one of the eight views over a corner; on a tie stay at the top front, so that it does not change which face is where
    const right = d[0] / len + 0.12 >= 0;
    const top = d[1] / len + 0.3 >= 0;
    const front = d[2] / len + 0.3 >= 0;
    const yaw = front ? (right ? 0.6 : -0.6) : right ? Math.PI - 0.6 : -(Math.PI - 0.6);
    view.setCamera(yaw, top ? 0.48 : -0.44, 600);
  }

  // ---------- moves ----------
  function push(m, tag, ms) {
    C.applyMove(cube, m);
    const last = log[log.length - 1];
    if (last && C.faceOf(last.m) === C.faceOf(m)) {
      const pw = ((last.m % 3) + 1 + (m % 3) + 1) % 4;
      log.pop();
      if (pw) log.push({ m: C.faceOf(m) * 3 + pw - 1, tag: last.tag === tag ? tag : undefined });
    } else {
      log.push({ m, tag });
    }
    queue.push({ m, tag, ms });
    afterChange();
  }
  function undo() {
    if (!log.length) return;
    const inv = C.invertMove(log.pop().m);
    C.applyMove(cube, inv);
    queue.push({ m: inv });
    afterChange();
  }
  function afterChange() {
    const was = solvedNow;
    solvedNow = cur.info.isDone(cube);
    if (solvedNow && !was && !counted) {
      counted = true;
      if (!revealed) {
        stats.done++;
        if (usedHints) stats.streak = 0;
        else {
          stats.clean++;
          stats.streak++;
        }
      }
    }
    renderLog();
    pump();
  }
  async function pump() {
    if (pumping) return;
    pumping = true;
    const id = epoch;
    while (queue.length && id === epoch) {
      const it = queue.shift();
      showNow(it);
      await view.animate(it.m, it.ms || (queue.length > 2 ? 110 : it.m % 3 === 1 ? 300 : 230));
      if (id !== epoch) break;
      App.drawNet();
    }
    pumping = false;
    if (queue.length) pump();
    else idle();
  }
  function idle() {
    showNow(null);
    renderResult();
    renderStats();
    App.drawNet();
  }
  function restart() {
    cube = Uint8Array.from(cur.info.start);
    log = [];
    solvedNow = false;
    hardSet();
  }
  function playSolution(ms) {
    revealed = true;
    usedHints = true;
    if (!counted) stats.streak = 0;
    restart();
    for (const x of cur.info.moves) push(x.m, x.tag, ms || 520);
  }
  function playSetup() {
    restart();
    for (const m of cur.info.S) push(m, 'S', 420);
  }

  // ---------- display ----------
  function showNow(it) {
    const lv = topicDef().levels.find((l) => l.id === level());
    const title = cur.info.title.toLowerCase();
    const extra = isStep() || level() === 'all' || lv.label.toLowerCase() === title ? '' : ' · ' + lv.label.toLowerCase();
    $('now-step').textContent = 'Practice · ' + title + extra;
    $('now-seq').textContent = ''; // the step's move sequence belongs to Solve mode only
    $('now').classList.remove('has-seq');
    $('now-move').textContent = it ? C.moveName(it.m) : solvedNow ? (isStep() ? 'Done' : 'Solved') : '';
    const part = $('now-part');
    part.textContent = it ? partLabel(it.tag) : '';
    part.className = 'now-part ' + (it ? partClass(it.tag) : '');
  }
  function chips(box, moves) {
    box.textContent = '';
    let prevTag = null;
    moves.forEach((x, j) => {
      const first = x.tag ? x.tag.split('+')[0] : null;
      if (j > 0 && first !== prevTag) {
        const gap = document.createElement('span');
        gap.className = 'gap';
        box.appendChild(gap);
      }
      prevTag = x.tag ? x.tag.split('+').pop() : null;
      const b = document.createElement('span');
      b.className = 'mv ' + partClass(x.tag) + (x.tag && x.tag.includes('+') ? ' mixed' : '');
      b.textContent = C.moveName(x.m);
      b.dataset.m = x.m;
      if (x.tag) b.title = partLabel(x.tag);
      box.appendChild(b);
    });
  }
  function renderLog() {
    chips($('t-log'), log);
    $('t-count').textContent = log.length ? movesWord(log.length) : 'none yet';
    $('t-undo').disabled = !log.length;
    $('t-reset').disabled = !log.length;
  }
  function renderStats() {
    $('t-stats').innerHTML =
      '<div class="sum total"><b>' + stats.done + '</b>solved</div>' +
      '<div class="sum"><b>' + stats.clean + '</b>without hints</div>' +
      '<div class="sum"><b>' + stats.streak + '</b>streak without hints</div>';
  }
  function renderResult() {
    // running status (which squares hold, which pairs are joined) – the texts are built by steps.js and contain no user input
    const status = $('t-status');
    const text = !solvedNow && cur.info.status ? cur.info.status(cube) : '';
    status.innerHTML = text;
    status.hidden = !text;

    const el = $('t-result');
    if (!solvedNow) {
      el.hidden = true;
      return;
    }
    const ref = cur.info.moves.length;
    const n = log.length;
    let h;
    if (revealed) {
      h = 'The <b>sample solution</b> has ' + movesWord(ref) + '. Try repeating it yourself now (Restart), or go on to the next task.';
    } else {
      h = '<b>' + (isStep() ? 'Done!' : 'Solved!') + '</b> Your solution has ' + movesWord(n);
      if (n < ref) h += ' – ' + (ref - n) + ' fewer than the sample.';
      else if (n === ref) h += ', the same as the sample.';
      else h += '; the sample has ' + movesWord(ref) + '.';
      h += ' Sample: <span class="alg wrap">' + cur.info.sample + '</span>';
    }
    el.innerHTML = h; // the text is built by the page itself and contains no user input
    el.hidden = false;
  }
  function renderHints() {
    const box = $('t-hints');
    box.textContent = '';
    const all = cur.info.hints;
    all.slice(0, hints).forEach((hint, i) => {
      const el = document.createElement('section');
      el.className = 'step open';
      const head = document.createElement('button');
      head.type = 'button';
      head.className = 'step-head';
      const title = document.createElement('span');
      title.textContent = hint.title;
      const n = document.createElement('span');
      n.className = 'n';
      n.textContent = 'hint ' + (i + 1);
      head.append(title, n);
      head.addEventListener('click', () => el.classList.toggle('open'));
      const body = document.createElement('div');
      body.className = 'step-body';
      body.innerHTML = hint.html; // the text is generated by drill.js or steps.js and contains no user input
      if (hint.action === 'solution') {
        const mv = document.createElement('div');
        mv.className = 'moves';
        chips(mv, cur.info.moves);
        body.appendChild(mv);
      }
      if (hint.action) {
        const p = document.createElement('p');
        p.className = 'hint-action';
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'btn';
        b.textContent = hint.action === 'setup' ? 'Apply the setup on the cube' : 'Play on the cube';
        b.addEventListener('click', hint.action === 'setup' ? playSetup : () => playSolution());
        p.appendChild(b);
        body.appendChild(p);
      }
      el.append(head, body);
      box.appendChild(el);
    });
    const btn = $('t-hint');
    btn.disabled = hints >= all.length;
    btn.textContent = hints >= all.length ? 'All hints shown' : (hints ? 'Next hint' : 'Hint') + ' · ' + (hints + 1) + ' of ' + all.length;
    $('t-solution').hidden = hints >= all.length;
  }
  function reveal(n) {
    const before = hints;
    hints = Math.min(cur.info.hints.length, n);
    if (hints === before) return;
    usedHints = true;
    renderHints();
    applyMarks();
    App.drawNet();
    const hl = cur.info.hints[hints - 1].highlight;
    if (topic === 'squares' && isStep() && hl && hl.length) aimAtPieces(hl);
    const box = $('t-hints');
    const el = box.children[before];
    const panel = box.closest('.panel');
    if (el && panel.scrollHeight > panel.clientHeight + 4) {
      panel.scrollTo({ top: Math.max(0, el.offsetTop - panel.offsetTop - 12), behavior: 'smooth' });
    } else if (el && el.scrollIntoView) {
      el.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
    }
  }

  // ---------- controls ----------
  function segButton(box, id, label, pressed, onClick) {
    const b = document.createElement('button');
    b.type = 'button';
    b.textContent = label;
    b.dataset.id = id;
    b.setAttribute('aria-pressed', String(pressed));
    b.addEventListener('click', onClick);
    box.appendChild(b);
  }
  const press = (box, id) => {
    for (const x of box.children) x.setAttribute('aria-pressed', String(x.dataset.id === id));
  };
  // The task buttons of every step are rendered at once, stacked in a single grid cell; only the current step's
  // set is visible. The row therefore always has the height of the tallest set, at any window width, and the page
  // below the header doesn't jump when the step changes.
  const levelSets = {};
  function buildLevels() {
    const box = $('levels');
    if (!box.childElementCount) {
      for (const t of TOPICS) {
        const set = document.createElement('div');
        set.className = 'seg level-set';
        for (const lv of t.levels) {
          segButton(set, lv.id, lv.label, lv.id === levelOf[t.id], () => {
            levelOf[t.id] = lv.id;
            press(set, lv.id);
            newCase();
          });
        }
        levelSets[t.id] = set;
        box.appendChild(set);
      }
    }
    // tasks that only exist when the squares are parked in a best-fit position
    for (const t of TOPICS) {
      for (const lv of t.levels) {
        if (lv.fit) levelSets[t.id].querySelector('[data-id="' + lv.id + '"]').hidden = S.match();
      }
      if (t.levels.some((lv) => lv.fit && lv.id === levelOf[t.id]) && S.match()) {
        levelOf[t.id] = t.levels.find((lv) => !lv.fit).id;
        press(levelSets[t.id], levelOf[t.id]);
      }
      if (t.matchLabel) $('topics').querySelector('[data-id="' + t.id + '"]').textContent = S.match() ? t.matchLabel : t.label;
    }
    for (const id in SD.GUIDES) $('g-' + id).innerHTML = SD.GUIDES[id]; // texts from steps.js
    $('g-orient-title').textContent = S.match() ? 'How to orient the edges' : 'How to align the squares and orient the edges';
    for (const id in levelSets) levelSets[id].classList.toggle('inactive', id !== topic);
    // the guide and the notation hint belong to the chosen step
    for (const el of document.querySelectorAll('[data-guide]')) el.hidden = el.dataset.guide !== topic;
    $('t-input').placeholder = topic === 'comm' ? "Or type: [R' D' R, U2]" : "Or type moves: R U R' U'";
  }
  for (const t of TOPICS) {
    segButton($('topics'), t.id, t.label, t.id === topic, () => {
      if (topic === t.id) return;
      topic = t.id;
      press($('topics'), topic);
      buildLevels();
      newCase();
    });
  }
  buildLevels();
  // the way the squares are built changed: other tasks, other guides, and a new task
  $('match').addEventListener('change', () => {
    S.setMatch($('match').checked);
    buildLevels();
    if (topic === 'comm') return;
    if (active) newCase();
    else cur = null;
  });

  // two rows of three faces, opposite faces one below the other
  ['U', 'R', 'F', 'D', 'L', 'B'].forEach((face) => {
    const col = document.createElement('div');
    col.className = 'pad-col';
    [0, 2, 1].forEach((k) => {
      const m = C.FACES.indexOf(face) * 3 + k;
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'mv';
      b.textContent = C.moveName(m);
      b.dataset.m = m;
      b.addEventListener('click', () => push(m));
      col.appendChild(b);
    });
    $('t-pad').appendChild(col);
  });
  $('t-form').addEventListener('submit', (e) => {
    e.preventDefault();
    const err = $('t-error');
    let moves;
    try {
      moves = D.parseNotation($('t-input').value);
    } catch (ex) {
      err.textContent = ex.message;
      err.hidden = false;
      return;
    }
    err.hidden = true;
    $('t-input').value = '';
    for (const m of moves) push(m);
  });
  $('t-undo').addEventListener('click', undo);
  $('t-reset').addEventListener('click', restart);
  $('t-next').addEventListener('click', () => newCase());
  $('t-next2').addEventListener('click', () => newCase());
  $('t-hint').addEventListener('click', () => reveal(hints + 1));
  $('t-solution').addEventListener('click', () => {
    reveal(cur.info.hints.length);
    playSolution();
  });
  $('t-demo').addEventListener('click', () => {
    newCase(commCase(D.pick('pure', cur && cur.c)));
    reveal(cur.info.hints.length);
    const panel = $('t-hints').closest('.panel');
    if (panel.scrollHeight > panel.clientHeight + 4) panel.scrollTo({ top: 0, behavior: 'smooth' });
    else $('t-title').scrollIntoView({ block: 'start', behavior: 'smooth' });
    playSolution(800);
  });
  document.addEventListener('keydown', (e) => {
    if (!active || e.ctrlKey || e.metaKey || e.altKey) return;
    const el = e.target;
    if (el.tagName === 'INPUT' && el.type === 'text') return;
    const f = e.key.length === 1 ? C.FACES.indexOf(e.key.toUpperCase()) : -1;
    if (f >= 0) {
      e.preventDefault();
      push(f * 3 + (e.shiftKey ? 2 : 0));
    } else if (e.key === '2') {
      const last = log[log.length - 1];
      if (last && last.m % 3 !== 1) push(last.m);
    } else if (e.key === 'Backspace') {
      e.preventDefault();
      undo();
    } else if (e.key === 'Enter' && solvedNow && el.tagName !== 'BUTTON') {
      newCase();
    }
  });

  window.Trainer = {
    enter() {
      active = true;
      if (!cur) newCase();
      else {
        hardSet();
        aim();
      }
    },
    leave() {
      active = false;
      epoch++;
      queue.length = 0;
      view.finish();
    },
  };
})();
