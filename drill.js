/*
 * Commutator practice for the last corners: a pool of cases (a 3-cycle of corners, two or three twisted corners),
 * an analysis of the sample solution into graded hints, and a parser for the square-bracket notation.
 */
(function (root) {
  'use strict';
  const isNode = typeof module !== 'undefined' && module.exports;
  const C = isNode ? require('./cube.js') : root.Cube;
  const S = isNode ? require('./solver.js') : root.HeiseSolver;
  const { FACES, NORMALS, ROT, NAMES, POS, T, N, TWIST } = C;
  const I = S._internal;
  const { COL, FACE_WORD, pos, alg, joinAnd, movesWord } = I.text;

  const LEVELS = [
    { id: 'pure', label: 'No setup', test: (c) => c.kind === 'cycle3' && c.setup === 0 },
    { id: 'setup1', label: '1 setup move', test: (c) => c.kind === 'cycle3' && c.setup === 1 },
    { id: 'setup2', label: '2–3 setup moves', test: (c) => c.kind === 'cycle3' && c.setup >= 2 },
    { id: 'twist', label: 'Two twisted corners', test: (c) => c.kind === 'twist2' },
    { id: 'twist3', label: 'Three twisted corners', test: (c) => c.kind === 'twist3' },
    { id: 'all', label: 'Everything', test: () => true },
  ];

  // ---------- pool of cases ----------
  const statesAt = (p, slot) => {
    const out = [];
    for (let s = 0; s < 24; s++) if (POS[p * 24 + s] === slot) out.push(s);
    return out;
  };
  let pool = null;
  // After step 3 only corners out of five loose ones are left: the four top ones and DFR. The tasks are drawn from
  // the same five so that they look like the end of a real solve: all 180 3-cycles and 20 pairs of twisted corners,
  // each with its sample commutator, plus 20 triples of corners twisted the same way, which take two commutators.
  const LOOSE = I.LOOSE_CORNERS.slice().sort((a, b) => a - b);
  function build() {
    if (pool) return pool;
    const t = S.init();
    pool = [];
    const add = (st, kind) => {
      const found = I.findCommutator(st, kind === 'cycle3' ? t.cat3 : t.catTwist, { fewestSetup: true });
      if (!found) throw new Error('Drill: no commutator found for the case');
      pool.push({ st, kind, found, setup: found.S.length });
    };
    for (let x = 0; x < LOOSE.length; x++) {
      const i = LOOSE[x];
      for (let y = x + 1; y < LOOSE.length; y++) {
        const j = LOOSE[y];
        for (let z = y + 1; z < LOOSE.length; z++) {
          const k = LOOSE[z];
          for (const [a, b, c] of [[i, j, k], [i, k, j]]) {
            for (const sa of statesAt(a, b)) {
              for (const sb of statesAt(b, c)) {
                for (const sc of statesAt(c, a)) {
                  if ((TWIST[a * 24 + sa] + TWIST[b * 24 + sb] + TWIST[c * 24 + sc]) % 3) continue;
                  const st = C.solved();
                  st[a] = sa;
                  st[b] = sb;
                  st[c] = sc;
                  add(st, 'cycle3');
                }
              }
            }
          }
        }
        for (const d of [1, 2]) {
          const st = C.solved();
          st[i] = statesAt(i, i).find((s) => TWIST[i * 24 + s] === d);
          st[j] = statesAt(j, j).find((s) => TWIST[j * 24 + s] === 3 - d);
          add(st, 'twist2');
        }
      }
    }
    // Three corners twisted the same way: the first commutator solves corner a and twists corner b over to the opposite
    // direction, the second one finishes b together with the third. Of the six ways to pick the starting pair, the one
    // with the fewest setup moves wins.
    const twistAt = (p, d) => statesAt(p, p).find((s) => TWIST[p * 24 + s] === d);
    const findTwist = (st) => I.findCommutator(st, t.catTwist, { fewestSetup: true });
    const second = (tag) => tag.split('+').map((x) => x + '#2').join('+');
    for (let x = 0; x < LOOSE.length; x++) {
      for (let y = x + 1; y < LOOSE.length; y++) {
        for (let z = y + 1; z < LOOSE.length; z++) {
          const trio = [LOOSE[x], LOOSE[y], LOOSE[z]];
          for (const d of [1, 2]) {
            const st = C.solved();
            for (const p of trio) st[p] = twistAt(p, d);
            let best = null;
            for (const a of trio) {
              for (const b of trio) {
                if (a === b) continue;
                const fake = C.solved();
                fake[a] = st[a];
                fake[b] = twistAt(b, 3 - d);
                const f1 = findTwist(fake);
                if (!f1) continue;
                const mid = C.applyAlg(st.slice(), f1.moves.map((q) => q.m));
                const f2 = findTwist(mid);
                if (!f2) continue;
                const moves = I.cancelTagged(f1.moves.concat(f2.moves.map((q) => ({ m: q.m, tag: second(q.tag) }))));
                const setup = f1.S.length + f2.S.length;
                const score = setup * 100 + moves.length;
                if (!best || score < best.score) best = { score, st, kind: 'twist3', found: [f1, f2], first: [a, b], mid, moves, setup };
              }
            }
            if (!best) throw new Error('Drill: no commutators found for three twisted corners');
            pool.push(best);
          }
        }
      }
    }
    return pool;
  }
  function pick(levelId, avoid) {
    const level = LEVELS.find((l) => l.id === levelId) || LEVELS[0];
    const list = build().filter(level.test);
    let c;
    do c = list[(Math.random() * list.length) | 0];
    while (list.length > 1 && c === avoid);
    return c;
  }

  // ---------- stickers ----------
  const faceOfVec = (v) => NORMALS.findIndex((n) => n[0] === v[0] && n[1] === v[1] && n[2] === v[2]);
  // which face the sticker with home face f points to when its piece is in state s
  const facing = (s, f) => faceOfVec(C.mvec(ROT[s], NORMALS[f]));
  const pieceAt = (st, slot) => {
    for (let p = 0; p < 8; p++) if (POS[p * 24 + st[p]] === slot) return p;
    return -1;
  };
  // the sticker of piece p that points to face `face` in state st (returns its home face = its color)
  const stickerOn = (st, p, face) => NAMES[p].split('').map((ch) => FACES.indexOf(ch)).find((f) => facing(st[p], f) === face);
  const locate = (st, s) => ({ slot: POS[s.piece * 24 + st[s.piece]], on: facing(st[s.piece], s.face) });

  const num = (n) => '<span class="num">' + n + '</span>';
  const fc = (f) => pos(FACES[f]);
  const where = (st, s) => {
    const l = locate(st, s);
    return 'corner ' + pos(NAMES[l.slot]) + ', ' + fc(l.on) + ' face';
  };
  const setupHelps = (n) => (n === 1 ? 'A single setup move will help' : n + ' setup moves will help');
  const notation = (c) => {
    const f = c.found;
    const core = '[' + C.algToString(f.P) + ', ' + C.algToString(f.Q) + ']';
    return f.S.length ? '[' + C.algToString(f.S) + ' : ' + core + ']' : core;
  };

  // ---------- three twisted corners ----------
  const twWord = (d) => (d === 1 ? 'clockwise' : 'counterclockwise');
  const twistOf = (st, p) => TWIST[p * 24 + st[p]];
  // what the commutator is made of: the twisting (insertion) part, the turn of the working layer and two positions in it
  const geom = (f) => {
    const insFirst = f.P.length > 1;
    const ins = insFirst ? f.P : f.Q;
    const turn = insFirst ? f.Q : f.P;
    const W = C.faceOf(turn[0]);
    const b = I.insertionInfo(ins, W)[0].slot;
    let cSlot = -1;
    for (let p = 0; p < 8; p++) if (POS[p * 24 + T[(turn[0] * N + p) * 24]] === b) cSlot = p;
    return { insFirst, ins, turn, W, b, cSlot };
  };
  const PART_WORD = { S: 'setup', A: 'part A', B: 'part B', "A'": "A' – undo", "B'": "B' – undo", "S'": 'undo the setup' };
  function analyzeTwist3(c) {
    const st = c.st;
    const [f1, f2] = c.found;
    const [a, b] = c.first;
    const bad = LOOSE.filter((p) => st[p] !== 0);
    const third = bad.find((p) => p !== a && p !== b);
    const d = twistOf(st, a);
    const dir = twWord(d);
    const opp = twWord(3 - d);
    const inv = C.invertAlg;
    const cornerAt = (p) => 'corner ' + pos(NAMES[p]);
    const tagLabels = {};
    for (const tg in PART_WORD) {
      tagLabels[tg] = 'Commutator 1: ' + PART_WORD[tg];
      tagLabels[tg + '#2'] = 'Commutator 2: ' + PART_WORD[tg];
    }
    const info = {
      kind: 'twist3', st, bad, S: [], marks: [], hints: [], tagLabels,
      moves: c.moves, rawLen: f1.raw.length + f2.raw.length,
      notation: notation({ found: f1 }) + ' ' + notation({ found: f2 }),
      scramble: inv(c.moves.map((x) => x.m)),
      start: st, isDone: C.isSolved,
      title: 'Three twisted corners',
      task: 'Three corners are in the right positions, but all of them are twisted the same way. One commutator can\'t fix them – solve them with two, one after the other.',
    };
    const describe = (f, before) => {
      const g = geom(f);
      const lw = fc(g.W);
      const at = pos(NAMES[g.b]);
      const tdir = twWord(TWIST[g.b * 24 + C.stateOfAlg(g.ins)[g.b]]);
      const part = (cls, name, moves, text) => '<li><span class="tag ' + cls + '">' + name + '</span> ' + alg(moves) + ' – ' + text + '</li>';
      const rows = [];
      if (f.S.length) rows.push(part('tS', 'S', f.S, 'setup: both corners move into the ' + lw + ' layer (positions ' + at + ' and ' + pos(NAMES[g.cSlot]) + ').'));
      if (g.insFirst) {
        rows.push(
          part('tA', 'A', f.P, 'twisting sequence: twists the corner at position ' + at + ' ' + tdir + '.'),
          part('tB', 'B', f.Q, 'turns the ' + lw + ' layer; the second corner arrives at the same position.'),
          part('tA2', 'A\'', inv(f.P), 'twists it the opposite way and cleans up everything A messed up.'),
          part('tB2', 'B\'', inv(f.Q), 'turns the layer back.'));
      } else {
        rows.push(
          part('tA', 'A', f.P, 'turns the ' + lw + ' layer; the second corner arrives at position ' + at + '.'),
          part('tB', 'B', f.Q, 'twisting sequence: twists it ' + tdir + '.'),
          part('tA2', 'A\'', inv(f.P), 'turns the layer back; the first corner is at position ' + at + ' again.'),
          part('tB2', 'B\'', inv(f.Q), 'twists it the opposite way and cleans up everything B messed up.'));
      }
      if (f.S.length) rows.push(part('tS', 'S\'', inv(f.S), 'undoes the setup.'));
      const after = C.applyAlg(before.slice(), f.moves.map((x) => x.m));
      const how = (s, p) => (s[p] === 0 ? 'solved' : 'twisted ' + twWord(twistOf(s, p)));
      const res = bad.map((p) => '<li>Corner ' + pos(NAMES[p]) + ': ' +
        (before[p] === after[p] ? how(after, p) + ' (unchanged)' : how(before, p) + ' → <b>' + how(after, p) + '</b>') + '</li>');
      return '<p><span class="alg">' + notation({ found: f }) + '</span></p><ul>' + rows.join('') + '</ul>' +
        '<p>The twisting sequence ' + alg(g.ins) + ' is the four-move sequence ' + alg(g.ins.slice(0, 4)) + ' done twice, minus the last move.</p>' +
        '<p>What this changes:</p><ul>' + res.join('') + '</ul>';
    };
    info.hints.push({
      title: 'Which corners and how',
      highlight: bad,
      html: '<p>' + joinAnd(bad.map((p) => pos(NAMES[p]))) + ' – these three corners are in the right positions, and all of them are twisted ' + dir + '.</p>' +
        '<p>A twisting commutator always twists two corners in opposite directions: one clockwise, the other counterclockwise. That\'s why one commutator can\'t solve three corners twisted the same way, but two can.</p>',
    });
    info.hints.push({
      title: 'How to split it',
      highlight: [a, b],
      html: '<p>Pick two of them (the sample solution takes ' + pos(NAMES[a]) + ' and ' + pos(NAMES[b]) + ') and do a twisting commutator on them so that ' + cornerAt(a) + ' ends up solved. ' +
        'Corner ' + pos(NAMES[b]) + ' gets twisted ' + dir + ' once more along the way – and a corner twisted ' + dir + ' twice looks the same as one twisted ' + opp + ' once.</p>' +
        '<p>That leaves ' + cornerAt(b) + ' (' + opp + ') and ' + cornerAt(third) + ' (' + dir + '): an ordinary pair of twisted corners, which the second commutator takes care of.</p>' +
        '<p>Which pair you start with is up to you. The sample solution takes the one that needs the fewest setup moves.</p>',
    });
    info.hints.push({ title: 'First commutator', highlight: [a, b], html: describe(f1, st) });
    info.hints.push({ title: 'Second commutator', highlight: [b, third], html: describe(f2, c.mid) });
    const done = c.moves.length;
    let sum = '<p>Both commutators, one after the other: <span class="alg">' + info.notation + '</span>';
    if (done < info.rawLen) {
      sum += '. Written out, that\'s ' + movesWord(info.rawLen) + '; at the seams between the parts, adjacent moves of the same face merge or cancel, so you only need <b>' + movesWord(done) + '</b>:</p>';
    } else {
      sum += ' = <b>' + movesWord(done) + '</b>:</p>';
    }
    info.hints.push({ title: 'Full solution', action: 'solution', highlight: bad, html: sum });
    info.sample = info.notation;
    info.realNote = 'This is the sample solution in reverse, so only look at it when you want to solve on a real cube.';
    return info;
  }

  // ---------- analysis of a case ----------
  function analyze(c) {
    if (c.kind === 'twist3') return analyzeTwist3(c);
    const st = c.st;
    const f = c.found;
    const insFirst = f.P.length > 1;
    const ins = insFirst ? f.P : f.Q; // the insertion (or twisting) part
    const turn = insFirst ? f.Q : f.P; // the turn of the working layer
    const W = C.faceOf(turn[0]);
    const Wb = (W + 3) % 6;
    const v = C.applyAlg(st.slice(), f.S); // the state after the setup
    const hit = I.insertionInfo(ins, W)[0];
    const b = hit.slot; // the position in the working layer that the first part changes
    let cSlot = -1; // the position that the layer turn brings to b
    for (let p = 0; p < 8; p++) if (POS[p * 24 + T[(turn[0] * N + p) * 24]] === b) cSlot = p;
    const bad = [];
    for (let p = 0; p < 8; p++) if (st[p] !== 0) bad.push(p);
    const info = {
      kind: c.kind, st, bad, S: f.S, A: f.P, B: f.Q, ins, turn, insFirst, W, b, c: cSlot,
      moves: f.moves, rawLen: f.raw.length, notation: notation(c),
      scramble: C.invertAlg(f.moves.map((x) => x.m)),
      marks: [], hints: [],
      // the common task shape for trainer.js (the tasks of steps 1–3 from steps.js have the same one)
      start: st, isDone: C.isSolved,
    };
    const inv = C.invertAlg;
    const lw = fc(W);
    const hasSetup = f.S.length > 0;
    const full = '<p>All together: <span class="alg">' + info.notation + '</span></p>';

    if (c.kind === 'cycle3') {
      const a = hit.piece; // where the insertion takes the corner from
      const pa = pieceAt(v, a);
      const pb = pieceAt(v, b);
      const pcc = pieceAt(v, cSlot);
      const s1 = { piece: pa, face: stickerOn(C.applyAlg(v.slice(), ins), pa, W), n: 1 };
      const sb = { piece: pb, face: stickerOn(v, pb, W) };
      const sc = { piece: pcc, face: stickerOn(v, pcc, W) };
      // sticker 1 = the inserted one, 2 = the position where it belongs, 3 = the remaining one
      const s2 = insFirst ? sb : sc;
      const s3 = insFirst ? sc : sb;
      s2.n = 2;
      s3.n = 3;
      const target = insFirst ? 2 : 3; // which sticker's position the insertion goes into
      info.marks = [s1, s2, s3];
      info.task = 'Three corners from the top layer and the free column are left, and they need to trade positions. Find a commutator that brings them home without breaking anything else.';
      info.title = 'Three corners';

      const line = (s, to) => '<li>' + num(s.n) + ' ' + COL[FACES[s.face]].f + ' sticker (' + where(st, s) + ') belongs where ' + num(to) + ' is</li>';
      info.hints.push({
        title: 'Where each sticker belongs',
        html: '<p>Don\'t follow whole corners – follow one sticker on each. They are numbered on the cube now and form a cycle:</p>' +
          '<ul>' + line(s1, 2) + line(s2, 3) + line(s3, 1) + '</ul>' +
          '<p>Move every sticker one step along this cycle and the whole corners are home.</p>',
      });

      const l1 = locate(v, s1);
      if (!hasSetup) {
        info.hints.push({
          title: 'Does it work without a setup?',
          html: '<p><b>Yes.</b> Stickers ' + num(2) + ' and ' + num(3) + ' are both on the ' + lw + ' face, so a plain turn of the ' + lw + ' layer moves one into the other\'s position. ' +
            'Sticker ' + num(1) + ' is in the opposite ' + fc(Wb) + ' layer and points sideways (' + fc(l1.on) + ' face); it can be inserted into the ' + lw + ' layer in three moves.</p>' +
            '<p>This is exactly the arrangement the eight-move commutator needs.</p>',
        });
      } else {
        info.hints.push({
          title: 'Does it work without a setup?',
          html: '<p><b>Not right away.</b> A commutator needs two stickers on one face and the third in the opposite layer, pointing sideways. Right now no face offers that arrangement.</p>' +
            '<p>' + setupHelps(f.S.length) + '. Try to find what gets the stickers into such an arrangement. The setup is undone at the end, so it may mess up anything for the time being.</p>',
        });
        info.hints.push({
          title: 'Setup',
          action: 'setup',
          html: '<p>Setup: ' + alg(f.S) + '. After it, stickers ' + num(2) + ' and ' + num(3) + ' are on the ' + lw +
            ' face (corners ' + pos(NAMES[locate(v, s2).slot]) + ' and ' + pos(NAMES[locate(v, s3).slot]) + ') and sticker ' + num(1) +
            ' is in the opposite ' + fc(Wb) + ' layer, pointing sideways (' + where(v, s1) + '); from there it can be inserted in three moves.</p>' +
            '<p>When you have finished the commutator, undo the setup: ' + alg(inv(f.S)) + '.</p>',
        });
      }

      info.hints.push({
        title: 'The insertion',
        html: '<p>The working layer is ' + lw + ' (' + FACE_WORD[FACES[W]] + '). ' + (hasSetup ? 'After the setup, the insertion ' : 'The insertion ') + alg(ins) +
          ' puts sticker ' + num(1) + ' into the position of sticker ' + num(target) + ' (corner ' + pos(NAMES[b]) + '):</p>' +
          '<ul><li>' + alg([ins[0]]) + ' takes the corner at position ' + pos(NAMES[b]) + ' out of the ' + lw + ' layer,</li>' +
          '<li>' + alg([ins[1]]) + ' slides the corner with sticker ' + num(1) + ' into its place,</li>' +
          '<li>' + alg([ins[2]]) + ' brings it back into the ' + lw + ' layer.</li></ul>' +
          '<p>Only one corner of the ' + lw + ' layer changes. Whatever gets messed up elsewhere is cleaned up later by the same insertion done backwards.</p>',
      });

      const part = (cls, name, moves, text) => '<li><span class="tag ' + cls + '">' + name + '</span> ' + alg(moves) + ' – ' + text + '</li>';
      let order;
      if (insFirst) {
        order = '<p>Sticker ' + num(1) + ' belongs exactly in the position of sticker ' + num(2) + ', which is where the insertion puts it. So <b>start with the insertion</b>:</p><ul>' +
          part('tA', 'A', f.P, 'inserts ' + num(1) + ' into the position of ' + num(2) + '.') +
          part('tB', 'B', f.Q, 'turns the ' + lw + ' layer so that sticker ' + num(3) + ' arrives at the same position.') +
          part('tA2', 'A\'', inv(f.P), 'takes sticker ' + num(3) + ' out to where ' + num(1) + ' was and returns sticker ' + num(2) + ' to the layer.') +
          part('tB2', 'B\'', inv(f.Q), 'turns the layer back, which carries sticker ' + num(2) + ' to the position of ' + num(3) + '.') + '</ul>';
      } else {
        order = '<p>Sticker ' + num(1) + ' belongs in the position of sticker ' + num(2) + ', but three moves can\'t insert it there: that position lies on the same side face as sticker ' + num(1) + ' (' + fc(l1.on) + '), but diagonally across from it' +
          '. So the insertion goes into the position of sticker ' + num(3) + ' instead, and you <b>start with the layer turn</b>, which brings sticker ' + num(2) + ' under the insertion:</p><ul>' +
          part('tA', 'A', f.P, 'brings sticker ' + num(2) + ' to the position the insertion goes into.') +
          part('tB', 'B', f.Q, 'inserts ' + num(1) + ' there and takes sticker ' + num(2) + ' out.') +
          part('tA2', 'A\'', inv(f.P), 'turns the layer back; sticker ' + num(1) + ' arrives at the position of ' + num(2) + ' and is home.') +
          part('tB2', 'B\'', inv(f.Q), 'brings sticker ' + num(2) + ' into the position of ' + num(3) + ' and takes sticker ' + num(3) + ' out to where ' + num(1) + ' was.') + '</ul>';
      }
      info.hints.push({ title: 'Order of the parts', html: order + full });
    } else {
      const dir = TWIST[b * 24 + C.stateOfAlg(ins)[b]] === 1 ? 'clockwise' : 'counterclockwise';
      const tw = (p) => (TWIST[p * 24 + st[p]] === 1 ? 'clockwise' : 'counterclockwise');
      info.task = 'Two corners are in the right positions, but twisted. Find a commutator that solves them without breaking anything else.';
      info.title = 'Two twisted corners';
      info.hints.push({
        title: 'Which corners and how',
        html: '<p>' + joinAnd(bad.map((p, i) => (i ? 'corner ' : 'Corner ') + pos(NAMES[p]) + ' is twisted ' + tw(p))) +
          '. Two corners can only be twisted like this, in opposite directions: a twisting sequence twists the first corner and its inverse twists the second.</p>',
      });
      if (!hasSetup) {
        info.hints.push({
          title: 'Does it work without a setup?',
          html: '<p><b>Yes.</b> Both corners are in the ' + lw + ' layer, so a layer turn can bring one of them exactly into the other\'s position.</p>',
        });
      } else {
        info.hints.push({
          title: 'Does it work without a setup?',
          html: '<p><b>Not right away.</b> The corners sit opposite each other across the center of the cube and have no layer in common. ' + setupHelps(f.S.length) +
            ', bringing one corner into the same layer as the other.</p>',
        });
        info.hints.push({
          title: 'Setup',
          action: 'setup',
          html: '<p>Setup: ' + alg(f.S) + '. After it, both twisted corners are in the ' + lw + ' layer (positions ' + pos(NAMES[b]) + ' and ' + pos(NAMES[cSlot]) + ').</p>' +
            '<p>When you have finished the commutator, undo the setup: ' + alg(inv(f.S)) + '.</p>',
        });
      }
      info.hints.push({
        title: 'Twisting sequence',
        html: '<p>The working layer is ' + lw + ' (' + FACE_WORD[FACES[W]] + '). The sequence ' + alg(ins) + ' twists the corner at position ' + pos(NAMES[b]) + ' ' + dir + '.</p>' +
          '<p>It is the four-move sequence ' + alg([ins[0], ins[1], ins[2], ins[3]]) + ' done twice, minus the last move: the corner leaves the ' + lw +
          ' layer twice and comes back twisted. Nothing else in the ' + lw + ' layer changes; the rest of the cube gets messed up for a while and is only cleaned up by the same sequence done backwards.</p>',
      });
      const part = (cls, name, moves, text) => '<li><span class="tag ' + cls + '">' + name + '</span> ' + alg(moves) + ' – ' + text + '</li>';
      let order;
      if (insFirst) {
        order = '<p><b>Start with the twisting sequence</b>, then bring in the second corner:</p><ul>' +
          part('tA', 'A', f.P, 'solves the corner at position ' + pos(NAMES[b]) + '.') +
          part('tB', 'B', f.Q, 'turns the ' + lw + ' layer; the second corner (from ' + pos(NAMES[cSlot]) + ') arrives at the same position.') +
          part('tA2', 'A\'', inv(f.P), 'twists it the opposite way and cleans up everything A messed up.') +
          part('tB2', 'B\'', inv(f.Q), 'turns the layer back.') + '</ul>';
      } else {
        order = '<p>The twisting sequence twists ' + dir + ', which is what the corner at position ' + pos(NAMES[cSlot]) + ' needs. So <b>start with the layer turn</b>, which brings it over:</p><ul>' +
          part('tA', 'A', f.P, 'brings the corner from ' + pos(NAMES[cSlot]) + ' to position ' + pos(NAMES[b]) + '.') +
          part('tB', 'B', f.Q, 'solves it.') +
          part('tA2', 'A\'', inv(f.P), 'turns the layer back; the original corner is at position ' + pos(NAMES[b]) + ' again.') +
          part('tB2', 'B\'', inv(f.Q), 'twists it the opposite way and cleans up everything B messed up.') + '</ul>';
      }
      info.hints.push({ title: 'Order of the parts', html: order + full });
    }

    const done = f.moves.length;
    let sum = '<p>The full notation <span class="alg">' + info.notation + '</span>';
    if (done < info.rawLen) {
      sum += ' comes to ' + movesWord(info.rawLen) + ' when written out. At the seams between the parts, adjacent moves of the same face merge or cancel, so you only need <b>' + movesWord(done) + '</b>:</p>';
    } else {
      sum += ' = <b>' + movesWord(done) + '</b>:</p>';
    }
    info.hints.push({ title: 'Full solution', action: 'solution', html: sum });
    info.sample = info.notation;
    info.realNote = 'This is the sample solution in reverse, so only look at it when you want to solve on a real cube.';
    return info;
  }

  // ---------- square-bracket notation ----------
  // [A, B] = A B A' B', [S : X] = S X S', (X)2 = X X. Returns an array of moves; on an error it throws an Error with an English message.
  function parseNotation(str) {
    const src = str.replace(/[’`´]/g, "'");
    let i = 0;
    function seq(stop) {
      const out = [];
      for (;;) {
        while (i < src.length && /\s/.test(src[i])) i++;
        if (i >= src.length) {
          if (stop) throw new Error('A closing bracket is missing.');
          return out;
        }
        const ch = src[i];
        if (stop && stop.includes(ch)) return out;
        if (ch === '[') {
          i++;
          const a = seq(',:]');
          const sep = src[i++];
          if (sep === ']') throw new Error('The square brackets are missing a comma or a colon: [A, B] or [S : X].');
          const b = seq(']');
          i++;
          out.push(...a, ...b, ...C.invertAlg(a));
          if (sep === ',') out.push(...C.invertAlg(b));
        } else if (ch === '(') {
          i++;
          const a = seq(')');
          i++;
          const rep = /^\d/.exec(src.slice(i));
          const n = rep ? parseInt(rep[0], 10) : 1;
          if (rep) i++;
          if (n < 1 || n > 6) throw new Error('A group in parentheses can be repeated 1 to 6 times.');
          for (let k = 0; k < n; k++) out.push(...a);
        } else {
          const mt = /^([URFDLB])(2'|'2|2|'|)/.exec(src.slice(i));
          if (!mt) throw new Error('I don\'t understand the character “' + ch + '”. You can use the moves U, D, R, L, F, B with \' or 2, and the brackets [A, B], [S : X].');
          i += mt[0].length;
          const k = mt[2].indexOf('2') >= 0 ? 1 : mt[2] === "'" ? 2 : 0;
          out.push(FACES.indexOf(mt[1]) * 3 + k);
        }
        if (out.length > 200) throw new Error('That\'s too many moves at once.');
      }
    }
    return seq(null);
  }

  const Drill = { LEVELS, build, pick, analyze, parseNotation, _internal: { locate, facing } };
  if (isNode) module.exports = Drill;
  else root.Drill = Drill;
})(typeof window !== 'undefined' ? window : globalThis);
