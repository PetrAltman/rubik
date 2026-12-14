// Test of the practice for steps 1–3: node test-steps.js [number of tasks per level] [match]
// "match" = the colors between the squares match right away; otherwise the squares are parked in a best-fit position (Heise)
const C = require('./cube.js');
const S = require('./solver.js');
const SD = require('./steps.js');
const D = require('./drill.js');
const { POS, FACES, NAMES, GOOD, ROT, NORMALS, INDEX: P } = C;
const I = S._internal;
const X = SD._internal;

const perLevel = parseInt(process.argv[2] || '40', 10);
const match = process.argv[3] === 'match';
S.setMatch(match);
console.log('squares: ' + (match ? 'matching colors' : 'best fit'));
const eoIndex = (r) => r.steps.findIndex((s) => s.kind === 'eo');
let fails = 0;
const check = (ok, msg) => {
  if (!ok && fails++ < 20) console.log('FAIL: ' + msg);
};
const apply = (st, moves) => C.applyAlg(Uint8Array.from(st), moves);
const same = (a, b) => a.every((x, i) => x === b[i]);
const slot = (p, st) => NAMES[POS[p * 24 + st[p]]];

const M = I.mirror;
const fv = (v) => NORMALS.findIndex((n) => n[0] === v[0] && n[1] === v[1] && n[2] === v[2]);
const facing = (s, f) => fv(C.mvec(ROT[s], NORMALS[f])); // where the sticker with home face f points
const fU = FACES.indexOf('U'), fF = FACES.indexOf('F'), fR = FACES.indexOf('R');
const WHITE = ['UF', 'UL', 'UB', 'UR'].map((n) => P[n]);
const f2l = (st) => I.F2L.every((p) => st[p] === 0);
const ruBad = (st) => I.LOOSE_EDGES.filter((e) => !GOOD[e * 24 + st[e]]).length;
// incorrect edges by what you can see on the cube: a white edge on top with white on the side
const whiteWrong = (st) => WHITE.filter((e) => slot(e, st).includes('U') && facing(st[e], fU) !== fU);
const edgeAt = (st, name) => I.LOOSE_EDGES.find((e) => slot(e, st) === name);

// 1) random "F2L minus the column + the rest" states are reachable and have the requested number of edges that are wrong for R, U
for (let i = 0; i < 250; i++) {
  const want = [0, 2, 4, null, 'any'][i % 5];
  const st = X.randomLoose(want);
  check(f2l(st), 'randomLoose: F2L is not solved');
  const bad = ruBad(st);
  check(typeof want === 'number' ? bad === want : bad % 2 === 0, 'randomLoose: ' + bad + ' wrong edges instead of ' + want);
  let res = null;
  try {
    res = S.solveState(st);
  } catch (e) {
    check(false, 'randomLoose: the state cannot be solved – ' + e.message);
  }
  if (res) check(C.isSolved(apply(st, [].concat(...res.steps.map((s) => s.moves.map((x) => x.m))))), 'randomLoose: the solution does not solve the cube');
}

// 2) mirroring (F<->R, L<->B) agrees with the moves
for (let i = 0; i < 300; i++) {
  const a = C.randomScramble(20);
  check(same(M.state(C.stateOfAlg(a)), C.stateOfAlg(a.map(M.move))), 'mirroring the state does not agree with mirroring the moves');
}

// 3) Heise's edge classification: what the guide says holds on the cube
{
  let goals = 0;
  for (let i = 0; i < 6000; i++) {
    const st = X.randomLoose('any');
    for (const e of I.LOOSE_EDGES) {
      const up = slot(e, st).includes('U');
      const want = NAMES[e] === 'FR' ? (up ? 'neutral' : st[e] === 0 ? 'ok' : 'bad') : up ? (facing(st[e], fU) === fU ? 'ok' : 'bad') : 'neutral';
      check(I.edgeClass(e, st) === want, 'edge classification is off: edge ' + NAMES[e] + ' at position ' + slot(e, st));
    }
    // watching the white edges on top is enough
    check(I.eoGoal(st) === (whiteWrong(st).length === 0), 'the orientation goal is not "no white on the side"');
    if (!I.eoGoal(st)) continue;
    goals++;
    // the white in the column shows which side face gets turned afterwards
    const fr = I.frameOf(st);
    const col = I.columnEdge(st);
    check(fr.ru || fr.fu, 'after orientation the edges are not right for any pair of faces');
    if (NAMES[col] === 'FR') check(fr.ru && fr.fu, 'green-red in the column: both pairs of faces should work');
    else check(facing(st[col], fU) === fF ? fr.ru && !fr.fu : fr.fu && !fr.ru, 'the white in the column does not point at the right face');
  }
  check(goals >= 300, 'too few states without an incorrect edge (' + goals + ')');
}

// 4) the maneuvers from the guide
{
  const seen = { swapR: 0, swapF: 0, crissA: 0, crissB: 0 };
  const bring = { R: { UF: "U'", UB: 'U', UL: 'U2' }, F: { UR: 'U', UL: "U'", UB: 'U2' } };
  for (let i = 0; i < 8000; i++) {
    const st = X.randomLoose('any');
    const col = I.columnEdge(st);
    if (NAMES[col] === 'FR') continue;
    const front = facing(st[col], fU) === fF; // the white in the column faces front
    const wrong = whiteWrong(st);
    // simple swap with the face the white in the column is not on: the column edge comes out correct, the incorrect one gets put away as neutral
    const face = front ? 'R' : 'F';
    for (const e of wrong) {
      const u = bring[face][slot(e, st)];
      if (!u) continue; // sits right above the face being turned – it just rides aside and comes back
      const after = apply(st, C.parseAlg(face === 'R' ? 'R ' + u + " R'" : "F' " + u + ' F'));
      seen['swap' + face]++;
      check(f2l(after) && whiteWrong(after).length === wrong.length - 1 && I.edgeClass(col, after) === 'ok' && I.columnEdge(after) === e,
        'simple swap with face ' + face + ' did not fix the edge from ' + slot(e, st));
      // the edge that was put away has white on the opposite side from the previous one
      check((facing(after[e], fU) === fF) !== front, 'after a simple swap the edge in the column does not have white on the opposite side');
    }
    // criss/cross: incorrect edges at UF and UR; it starts with the face the white in the column is on
    const pos = wrong.map((e) => slot(e, st));
    if (pos.includes('UF') && pos.includes('UR')) {
      const after = apply(st, C.parseAlg(front ? "F R' F' R" : "R' F R F'"));
      seen[front ? 'crissA' : 'crissB']++;
      check(f2l(after) && whiteWrong(after).length === wrong.length - 2, 'criss/cross did not fix the edges from UF and UR');
    }
    // criss/cross cycles the edges from UF, UR and the column
    const before = ['UF', 'UR', 'FR'].map((n) => edgeAt(st, n));
    const cyc = apply(st, C.parseAlg("F R' F' R"));
    check(edgeAt(cyc, 'FR') === before[0] && edgeAt(cyc, 'UF') === before[1] && edgeAt(cyc, 'UR') === before[2], 'criss/cross does not cycle the edges UF → column → UR → UF');
  }
  for (const k of Object.keys(seen)) check(seen[k] >= 50, 'maneuver ' + k + ' could not be tried out (' + seen[k] + ')');
}

// 5) edge orientation in the solver: the shortest solution always breaks down into named maneuvers
{
  const frames = { RU: 0, FU: 0 };
  for (let i = 0; i < 80; i++) {
    const base = C.stateOfAlg(C.randomScramble(25));
    const r = S.solveState(base);
    let st = Uint8Array.from(base);
    const iEo = eoIndex(r);
    check(iEo === (match ? 4 : 5), 'edge orientation is not where it should be');
    for (let k = 0; k < iEo; k++) st = apply(st, r.steps[k].moves.map((x) => x.m));
    const eo = r.steps[iEo];
    const moves = eo.moves.map((x) => x.m);
    check(eo.parts.every((p) => ['turn', 'swap', 'criss'].includes(p.kind)), 'orientation: a part without a name');
    check(moves.length === I.orientEdges(st).optimal, 'orientation: the breakdown into maneuvers is not the shortest');
    check(moves.every((m) => 'URF'.includes(FACES[C.faceOf(m)])), 'orientation: moves other than U, R, F');
    for (const x of eo.moves) if (x.tag) check(x.tag.split('+').every((t) => eo.tagLabels[t]), 'orientation: a tag without a name');
    st = apply(st, moves);
    check(I.eoGoal(st), 'orientation: an incorrect edge is left');
    const fr = I.frameOf(st);
    const frame = r.steps[iEo + 1].frame;
    frames[frame]++;
    check(frame === (fr.ru ? 'RU' : 'FU'), 'step 3: wrong side face chosen');
    for (const s3 of r.steps.slice(iEo + 1, iEo + 4)) {
      // pairs are built with two faces only; the pair 3-cycle borrows the back one (the left one when mirrored)
      const faces = s3.kind === 'place' ? frame + (frame === 'RU' ? 'B' : 'L') : frame;
      check(s3.moves.every((x) => faces.includes(FACES[C.faceOf(x.m)])), 'step 3: moves outside the faces ' + faces);
      const wrongFace = frame === 'FU' ? 'R' : 'F';
      check(!new RegExp('moves? <span class="alg">' + wrongFace + '<|<span class="alg">' + wrongFace + '</span> and <span class="alg">U<').test(s3.html), 'step 3: the text talks about the wrong face');
    }
  }
  check(frames.RU >= 15 && frames.FU >= 15, 'step 3: both side faces should come up about equally often (' + JSON.stringify(frames) + ')');
}

// 5b) step 3 the Heise way: normal pairs, units and pair 3-cycles
{
  const SL = I.UNIT_SLOTS;
  const { turns, cycles } = I.getUnitMacros();
  const rigid = (st) => SL.every((u) => st[u.c] === st[u.e]);
  const slotOfUnit = (st, u) => SL.findIndex((x) => x.c === POS[u.c * 24 + st[u.c]] && x.e === POS[u.e * 24 + st[u.e]]);
  // the units cover all the loose pieces and a normal pair is exactly one unit
  check(SL.length === 5 && new Set(SL.map((u) => u.c)).size === 5 && new Set(SL.map((u) => u.e)).size === 5, 'the units do not cover the loose pieces');
  check(I.NORMAL_PAIRS.every((i, k) => I.PAIRS[i].c === SL[k].c && I.PAIRS[i].e === SL[k].e), 'the normal pairs are not units');
  // "an R move can hide a normal pair in the column": from the top layer, after a suitable U turn, with the move R'
  for (const p of I.PAIRS) {
    if (!NAMES[p.c].includes('U') || !NAMES[p.e].includes('U')) continue;
    const hides = ['', 'U', "U'", 'U2'].some((u) => {
      const st = C.stateOfAlg(C.parseAlg((u + " R'").trim()));
      return st[p.c] === st[p.e] && POS[p.c * 24 + st[p.c]] === P.DFR && POS[p.e * 24 + st[p.e]] === P.FR;
    });
    check(hides === I.NORMAL_PAIRS.some((i) => I.PAIRS[i] === p), 'pair ' + NAMES[p.c] + '+' + NAMES[p.e] + ': hiding in the column does not agree with whether it is normal');
  }
  // a U move shifts the four top units, a pair 3-cycle cycles three including the column; nothing else changes
  for (const mc of turns.concat(cycles)) {
    const st = C.stateOfAlg(mc.moves);
    const movedUnits = SL.filter((u, i) => slotOfUnit(st, u) !== i).length;
    check(f2l(st) && rigid(st), 'maneuver ' + C.algToString(mc.moves) + ' breaks the units or the first two layers');
    if (mc.kind === 'cycle') check(movedUnits === 3 && slotOfUnit(st, SL[0]) !== 0 && mc.moves.length === 8, 'pair 3-cycle ' + C.algToString(mc.moves) + ' does not cycle three units including the column');
    else check(movedUnits === (mc.moves.length ? 4 : 0) && slotOfUnit(st, SL[0]) === 0, 'a U move should not move the column');
  }
  // all 120 unit arrangements: placing always finds them and the 3-cycle counts agree with the guide
  const seen = new Map([[new Uint8Array(20).join(), new Uint8Array(20)]]);
  const queue = [new Uint8Array(20)];
  while (queue.length) {
    const st = queue.shift();
    for (const mc of turns.concat(cycles)) {
      if (!mc.moves.length) continue;
      const nx = apply(st, mc.moves);
      if (!seen.has(nx.join())) {
        seen.set(nx.join(), nx);
        queue.push(nx);
      }
    }
  }
  const byCycles = [0, 0, 0, 0];
  for (const st of seen.values()) {
    const pl = I.placeUnits(st);
    check(!!pl, 'no placing of the units found');
    if (!pl) continue;
    byCycles[pl.cycles]++;
    check(pl.parts.filter((x) => x.kind === 'cycle').length === pl.cycles && pl.parts.every((x) => x.kind === 'turn' || x.kind === 'cycle'), 'placing: unknown part');
    check(C.isSolved(apply(st, [].concat(...pl.parts.map((x) => x.moves)))), 'placing the units does not solve the cube');
    check(pl.len <= [1, 9, 17, 25][pl.cycles], 'placing is longer than it should be (' + pl.len + ' moves, ' + pl.cycles + ' 3-cycles)');
  }
  check(seen.size === 120 && byCycles.join() === '4,48,64,4', 'unit arrangements: expected 120 and the counts 4/48/64/4, got ' + seen.size + ' and ' + byCycles.join('/'));
  check(/4 need just a top-face turn, 48 need one 3-cycle, 64 need two and 4 need three/.test(SD.GUIDES.pairs), 'the guide does not state the arrangement counts that the computation gave');

  // full solution: two normal pairs with the frame's moves, then only turns and 3-cycles; the pairs never come apart during placing
  const ncyc = [0, 0, 0, 0];
  for (let i = 0; i < 80; i++) {
    const base = C.stateOfAlg(C.randomScramble(25));
    const r = S.solveState(base);
    const iA = eoIndex(r) + 1;
    const [sA, sB, sC] = r.steps.slice(iA, iA + 3);
    const fu = sC.frame === 'FU';
    const ms = (st) => (fu ? M.state(st) : st);
    const mp = (p) => (fu ? { c: M.piece[p.c], e: M.piece[p.e] } : p);
    let st = Uint8Array.from(base);
    for (let k = 0; k < iA + 2; k++) {
      st = apply(st, r.steps[k].moves.map((x) => x.m));
      // the squares may come apart while a pair is being built, but after the first pair they hold again
      if (k === iA) check(f2l(st) && ms(st)[mp(sA.pair).c] === ms(st)[mp(sA.pair).e], 'step 3: after the first pair the first two layers are not in place');
    }
    const prs = sC.pairs.map(mp); // the pairs in "R, U moves" terms
    check(sC.pairs.length === 2 && sA.pair.c === sC.pairs[0].c && sB.pair.c === sC.pairs[1].c, 'step 3: the pairs in the substeps do not agree');
    check(prs.every((p) => SL.some((u) => u.c === p.c && u.e === p.e)), 'step 3: a pair is not normal');
    check(f2l(st) && prs.every((p) => ms(st)[p.c] === ms(st)[p.e]), 'step 3: after the second pair the pairs do not hold or the first two layers are not in place');
    let x = Uint8Array.from(st);
    for (const part of sC.parts) {
      check(part.kind === 'turn' || part.kind === 'cycle', 'placing: unknown part ' + part.kind);
      check(typeof part.note === 'string' && typeof part.plan === 'string' && !/undefined|NaN|null/.test(part.note + part.plan), 'placing: a hole in the description of a part');
      x = apply(x, part.moves);
      check(f2l(x) && prs.every((p) => ms(x)[p.c] === ms(x)[p.e]), 'placing: after the part "' + part.label + '" the pairs or the first two layers do not hold');
    }
    check(same(x, apply(st, sC.moves.map((m) => m.m))), 'placing: the merged moves lead somewhere else than the parts one after another');
    check(sC.parts.filter((p) => p.kind === 'cycle').length === sC.cycles, 'placing: the number of 3-cycles does not agree');
    for (const m of sC.moves) if (m.tag) check(m.tag.split('+').every((t) => sC.tagLabels[t]), 'placing: a tag without a name');
    for (let p = 8; p < 20; p++) check(x[p] === 0, 'placing: edge ' + NAMES[p] + ' is not home');
    check(sC.pairs.every((p) => x[p.c] === 0), 'placing: a corner from a pair is not home');
    ncyc[sC.cycles]++;
  }
  check(ncyc[1] > ncyc[2] && ncyc[3] === 0, 'placing: one 3-cycle should be enough most of the time (' + ncyc.join('/') + ')');

  // three corners twisted the same way: two commutators in a row
  for (const names of [['UFR', 'UFL', 'UBL'], ['UBR', 'DFR', 'UFL']]) {
    for (const tw of [1, 2]) {
      const st = new Uint8Array(20);
      for (const nme of names) {
        const p = P[nme];
        for (let q = 1; q < 24; q++) if (POS[p * 24 + q] === p && C.TWIST[p * 24 + q] === tw) st[p] = q;
      }
      const plan = I.cornerPlan(st);
      check(plan && plan.type === 'twist3' && plan.found.length === 2, 'three twisted corners: expected two commutators');
      if (plan) check(C.isSolved(apply(st, plan.moves.map((m) => m.m))), 'three twisted corners: the two commutators do not solve the cube');
      let res = null;
      try {
        res = S.solveState(st);
      } catch (e) {
        check(false, 'three twisted corners: the solver failed – ' + e.message);
      }
      if (res) check(C.isSolved(apply(st, [].concat(...res.steps.map((z) => z.moves.map((m) => m.m))))), 'three twisted corners: the solution does not solve the cube');
    }
  }
}

// states where only an inner square holds (a bottom edge at its center) and no outer one
const innerOnly = [];
for (let i = 0; i < 4000 && innerOnly.length < 25; i++) {
  const st = C.stateOfAlg(C.randomScramble(22));
  if (I.SQUARES.some((q) => !q.outer && I.squareTurn(q, st) >= 0) && !X.hasFit(st, 0)) innerOnly.push(st);
}
check(innerOnly.length >= 10, 'could not find states with only an inner square');

// The free column may be at any corner: all eight outer squares count as the first square, turned or not
// (with matching colors only in their final place), and the running status names them as they are on the cube.
{
  const U = FACES.indexOf('U');
  for (const view of X.VIEWS) {
    // a view is the cube turned as a whole: moves turned the same way lead to the same state
    const alg = C.randomScramble(20);
    const faceTo = (f) => (FACES[f] === 'U' || FACES[f] === 'D' ? f : FACES.indexOf('FLBR'['FLBR'.indexOf(FACES[f]) + view.k] || 'FLBR'['FLBR'.indexOf(FACES[f]) + view.k - 4]));
    const turned = alg.map((m) => faceTo(C.faceOf(m)) * 3 + (m % 3));
    const a = view.state(C.stateOfAlg(alg));
    const b = C.stateOfAlg(turned);
    const c = C.stateOfAlg(alg.map((m) => { const f = C.faceOf(m); const i = 'FRBL'.indexOf(FACES[f]); return (i < 0 ? f : FACES.indexOf('FRBL'[(i + view.k) % 4])) * 3 + (m % 3); }));
    check(same(a, b) || same(a, c), 'view ' + view.k + ': the turned cube does not match the turned moves');
    check(same(view.state(C.solved()), C.solved()), 'view ' + view.k + ': the solved cube is not solved');
  }
  const corners = ['DFL', 'DBL', 'DBR', 'DFR'];
  let seen = 0;
  for (const cn of corners) {
    for (const face of cn.slice(1)) {
      const side = cn.replace('D', '');
      const names = [cn, NAMES.find((n) => n.length === 2 && n.includes('D') && n.includes(face)), NAMES.find((n) => n.length === 2 && n.split('').sort().join('') === side.split('').sort().join(''))];
      for (let k = 0; k < 4; k++) {
        const st = C.stateOfAlg(C.randomScramble(22));
        for (const n of names) st[P[n]] = k ? C.FACE_ROT[FACES.indexOf(face)][k - 1] : 0;
        seen++;
        const f = X.fitAny(st);
        check(X.hasFit(st, 0) === (!match || k === 0 || !!(f && f.ks[0] === 0)), 'the square ' + names.join('+') + ' at ' + face + ' turned ' + k + '× ' + (match && k ? 'should not count' : 'does not count'));
        const text = X.squaresStatus(st);
        check(names.every((n) => text.includes(n)) && !/undefined|NaN|null/.test(text), 'the running status does not name the square ' + names.join('+') + ': ' + text);
      }
    }
  }
  check(seen === 32, 'not all eight squares were tried');
}

// the order of the squares per Heise: outer, inner, outer, outer
for (let i = 0; i < 40; i++) {
  const base = C.stateOfAlg(C.randomScramble(22));
  const r = S.solveState(base, { maxSteps: 4 });
  check(r.steps.map((s) => (I.SQUARES[s.square].outer ? 'o' : 'i')).join('') === 'oioo', 'the solver does not build the inner square second');
  // best fit: after every square the squares sit together as a block (square, 2×2×2, 2×2×3, all four), colors aside
  let st = Uint8Array.from(base);
  r.steps.forEach((s, k) => {
    st = apply(st, s.moves.map((x) => x.m));
    const f = I.fitsNow(st, k + 1);
    check(f, 'after square ' + (k + 1) + ' the squares do not sit in a best-fit position');
    check(s.fit && f && s.fit.debt === I.alignMoves(st, r.steps.slice(0, k + 1).map((y) => y.square), 8).length, 'square ' + (k + 1) + ': wrong aligning debt');
    check(!/undefined|NaN|null/.test(s.html), 'square ' + (k + 1) + ': a hole in the explanation');
  });
  const full = S.solveState(base);
  if (match) {
    // matching colors: every block is built in its final place and nothing is left to align
    check(r.steps.every((s) => s.fit.debt === 0 && s.turn === 0), 'matching colors: a square is not in its final place');
    check(f2l(st), 'matching colors: the first two layers are not in place after the four squares');
    check(full.steps[4].kind === 'eo' && !full.steps.some((s) => s.kind === 'align'), 'matching colors: there should be no aligning step');
    check(r.steps.every((s) => !/best.fit position;|do not match yet/.test(s.html)), 'matching colors: the explanation talks about colors being off');
  } else {
    check(full.steps[4].kind === 'align' && full.steps[5].kind === 'eo', 'aligning and edge orientation should follow the four squares');
    check(full.steps[4].moves.length === r.steps[3].fit.debt && full.steps[4].moves.length <= 3, 'aligning takes a different number of moves than promised');
    check(f2l(apply(st, full.steps[4].moves.map((x) => x.m))), 'the first two layers are not in place after aligning');
  }
  // the same scramble the other way round still gets solved, whatever the default is
  const other = S.solveState(base, { match: !match });
  check(other.match === !match && C.isSolved(apply(base, [].concat(...other.steps.map((s) => s.moves.map((x) => x.m))))), 'the other way of building the squares does not solve the cube');
}
{
  // A block has just two best-fit positions. With squares that are neighbors in the solved cube one of them is the solved one;
  // an inner square across the free column fits only with the colors off. Matching colors leave the solved position alone.
  const debts = { 2: {}, 3: {} };
  for (const n of [2, 3]) {
    for (const ids of I.chainsOf(n, false)) {
      const d = I.fitTargets(ids, false).map((x) => x.debt).join();
      debts[n][d] = (debts[n][d] || 0) + 1;
    }
    for (const ids of I.chainsOf(n, true)) check(I.fitTargets(ids, true).map((x) => x.debt).join() === '0', 'matching colors: a block has other positions than the solved one');
  }
  check(JSON.stringify(debts[2]) === '{"0,3":6,"1,2":2}', 'unexpected best-fit positions of a 2×2×2 block: ' + JSON.stringify(debts[2]));
  check(Object.keys(debts[3]).sort().join(' ') === '0,5 1,4 2,3', 'unexpected best-fit positions of a 2×2×3 block: ' + JSON.stringify(debts[3]));
  check(I.chainsOf(2, true).length === 6 && I.chainsOf(3, true).length === 6 && I.chainsOf(4, true).length === 4, 'matching colors: unexpected choice of squares');
  // every admissible start can be finished: three squares always have a fourth one
  for (const m of [false, true]) for (const n of [1, 2, 3]) for (const ids of I.chainsOf(n, m)) check(I.nextSquares(ids, m).length > 0, 'a dead end in the choice of squares');
}

// building a square in stages: corner + edge pair, second edge to the center, joining – and after each stage what the guide promises holds
for (let i = 0; i < 60; i++) {
  const base = C.stateOfAlg(C.randomScramble(22));
  const r = S.solveState(base, { maxSteps: 4 });
  let st = Uint8Array.from(base);
  const built = [];
  for (const step of r.steps) {
    const q = I.SQUARES[step.square];
    const kinds = step.stages.map((s) => s.kind).join(',');
    // a square that the scramble happens to leave built comes out as a step without moves and without stages
    check((!step.moves.length && !kinds) || (q.outer ? ['pair,centre,join', 'centre,pair,join'] : ['inner']).includes(kinds.replace(/,fit$/, '')), 'square: unknown procedure ' + kinds);
    const builtPieces = [].concat(...built.map((id) => I.SQUARES[id].pieces));
    let x = Uint8Array.from(st);
    const held = [];
    for (const sg of step.stages) {
      x = apply(x, sg.moves);
      if (sg.kind === 'pair') held.push((s) => s[sg.pieces[0]] === s[sg.pieces[1]]);
      if (sg.kind === 'centre') held.push((s) => q.rots.includes(s[sg.pieces[0]]));
      check(held.every((ok) => ok(x)), 'square: after the stage "' + sg.label + '" what should hold does not');
      if (sg.kind === 'pair' || sg.kind === 'centre') check(builtPieces.every((p) => x[p] === st[p]), 'square: after the stage "' + sg.label + '" the finished block is not back where it was');
      else check(built.concat(q.id).every((id) => I.squareTurn(I.SQUARES[id], x) >= 0), 'square: after the stage "' + sg.label + '" the squares do not hold');
      if (sg.kind === 'fit') check(sg.moves.length > 0 && sg === step.stages[step.stages.length - 1], 'square: an empty or misplaced "best fit" stage');
      check(typeof sg.note === 'string' && typeof sg.plan === 'string' && !/undefined|NaN|null/.test(sg.note + sg.plan), 'square: a hole in the description of a stage');
    }
    built.push(q.id);
    check(I.fitOf(built, x), 'square: the squares do not sit in a best-fit position after the step');
    // the step's merged moves lead to the same state and carry the stage tags
    st = apply(st, step.moves.map((m) => m.m));
    check(same(st, x), 'square: the merged moves lead somewhere else than the stages one after another');
    for (const m of step.moves) if (m.tag) check(m.tag.split('+').every((t) => step.tagLabels[t]), 'square: a tag without a name');
  }
}

// 6) tasks of all levels
const shapes = {};
const frames = {};
const stageOf = { sq1: 0, sq2: 1, sq3: 2, sq4: 3 };
for (const topic of SD.TOPICS) {
  for (const lv of topic.levels) {
    const t0 = Date.now();
    let len = 0;
    let worst = 0;
    for (let i = 0; i < perLevel; i++) {
      const t1 = Date.now();
      const ex = SD.make(lv.id);
      worst = Math.max(worst, Date.now() - t1);
      const name = lv.id + ' ' + C.algToString(ex.scramble);
      const moves = ex.moves.map((x) => x.m);
      len += moves.length;
      check(same(C.stateOfAlg(ex.scramble), ex.start), name + ': the scramble does not lead to the task state');
      check(!ex.isDone(ex.start), name + ': the task is already done');
      check(moves.length > 0 && ex.isDone(apply(ex.start, moves)), name + ': the sample solution does not complete the task');
      check(same(C.parseAlg(ex.sample), moves) && same(D.parseNotation(ex.sample), moves), name + ': the sample notation does not match the moves');
      check(ex.hints.length >= 2 && ex.hints[ex.hints.length - 1].action === 'solution', name + ': hints are missing');
      for (const h of ex.hints) {
        check(!/undefined|NaN|null/.test(h.title + h.html), name + ': a hole in the text – ' + h.title);
        check(!h.highlight || h.highlight.every((p) => Number.isInteger(p) && p >= 0 && p < C.N), name + ': bad highlight – ' + h.title);
      }
      for (const x of ex.moves) {
        if (x.tag) check(x.tag.split('+').every((t) => ex.tagLabels[t]), name + ': unknown part tag ' + x.tag);
      }
      check(typeof ex.title === 'string' && typeof ex.task === 'string' && typeof ex.realNote === 'string', name + ': description is missing');
      // the running status can be computed at every moment of the sample solution
      if (ex.status) {
        let st = Uint8Array.from(ex.start);
        for (let k = 0; k <= moves.length; k++) {
          check(!/undefined|NaN|null/.test(ex.status(st)), name + ': a hole in the running status');
          if (k < moves.length) st = apply(st, [moves[k]]);
        }
      }

      if (lv.id in stageOf) {
        const stage = stageOf[lv.id];
        check(stage === 0 || X.hasFit(ex.start, stage - 1), name + ': the previous block is not built in the task state');
        check(!X.hasFit(ex.start, stage), name + ': the task state already has the block');
        check(X.hasFit(apply(ex.start, moves), stage), name + ': the sample does not build the block');
        check(/inner/.test(ex.title) === (stage === 1), name + ': the inner square is not the second one');
        // an edge alone at its center (an inner square without an outer one) completes none of the tasks
        for (const st of innerOnly) check(!ex.isDone(st), name + ': an edge alone at its center completed the task');
      }
      if (lv.id === 'sqAll') check(X.hasFit(apply(ex.start, moves), 3), name + ': the four squares do not fit together at the end');
      if (lv.id === 'align') {
        // the guide claims: only turn a face when no piece of another square sits in it – the sample solution sticks to that
        const sq = S.solveState(ex.start, { maxSteps: 4, match: false }).steps.map((s) => I.SQUARES[s.square]);
        let st = Uint8Array.from(ex.start);
        for (const m of moves) {
          const f = FACES[C.faceOf(m)];
          for (const q of sq) {
            if (q.face === f) continue;
            check(!q.pieces.some((p) => slot(p, st).includes(f)), name + ': move ' + C.moveName(m) + ' tears apart the square at face ' + q.face);
          }
          st = apply(st, [m]);
        }
      }
      if (['swap', 'criss', 'eo'].includes(lv.id)) {
        check(f2l(ex.start) && whiteWrong(ex.start).length > 0, name + ': the task state has no incorrect edge');
        check(moves.every((m) => 'URF'.includes(FACES[C.faceOf(m)])), name + ': the sample also uses moves other than U, R, F');
        check(whiteWrong(apply(ex.start, moves)).length === 0, name + ': white on the side is left after the sample');
        const shape = X.shapeOf(S.solveState(ex.start).steps.find((s) => s.kind === 'eo').parts);
        if (lv.id !== 'eo') check(shape === lv.id, name + ': the sample is not a single ' + lv.id + ' (' + shape + ')');
        else shapes[shape] = (shapes[shape] || 0) + 1;
      }
      if (lv.id === 'both') check(whiteWrong(apply(ex.start, moves)).length === 0 && f2l(apply(ex.start, moves)), name + ': step 2 is not finished');
      if (topic.id === 'pairs') {
        // tasks for F, U moves are the mirror image of tasks for R, U
        const ms = (st) => (ex.frame === 'FU' ? M.state(st) : st);
        frames[ex.frame] = (frames[ex.frame] || 0) + 1;
        check(ex.frame === 'RU' || ex.frame === 'FU', name + ': the task does not say which face is turned');
        check(X.fixedOk(ms(ex.start)), name + ': the task state does not have the finished pieces in place');
        const fr = I.frameOf(ex.start);
        check(ex.frame === 'RU' ? fr.ru : fr.fu, name + ': the edges are not right for ' + ex.frame + ' moves');
        const faces = lv.id.startsWith('pair') ? ex.frame : ex.frame + (ex.frame === 'RU' ? 'B' : 'L');
        check(moves.every((m) => faces.includes(FACES[C.faceOf(m)])), name + ': the sample also uses moves other than ' + faces);
        const text = ex.task + ex.hints.map((h) => h.html).join(' ') + ex.status(ex.start);
        check(!new RegExp(ex.frame === 'FU' ? 'R and U' : 'F and U').test(text), name + ': the text talks about the wrong face');
        if (lv.id === 'pair1' || lv.id === 'all3') check(X.joinedNormal(ms(ex.start)).length === 0, name + ': a normal pair is already joined in the task state');
        if (lv.id === 'pair1') check(X.joinedNormal(ms(apply(ex.start, moves))).length >= 1 && f2l(apply(ex.start, moves)), name + ': the sample does not join a normal pair with the first two layers back in place');
        if (lv.id === 'pair2') check(X.joinedNormal(ms(ex.start)).length >= 1 && X.twoPairs(ms(apply(ex.start, moves))), name + ': the two pairs are not right');
        if (lv.id === 'place1' || lv.id === 'place2') {
          check(X.twoPairs(ms(ex.start)), name + ': the task state does not have two normal pairs in units');
          check(I.placeUnits(ms(ex.start)).cycles === (lv.id === 'place1' ? 1 : 2), name + ': a different number of pair 3-cycles');
          check(Object.values(ex.tagLabels).filter((l) => l === 'pair 3-cycle').length === (lv.id === 'place1' ? 1 : 2), name + ': the sample does not have the right number of 3-cycles');
        }
        if (lv.id.startsWith('place') || lv.id === 'all3') check(X.placed(ms(apply(ex.start, moves))), name + ': the edges are not in place at the end');
      }
    }
    console.log(lv.id.padEnd(6) + ' ' + perLevel + ' tasks, avg ' + (len / perLevel).toFixed(1) + ' moves, avg ' +
      ((Date.now() - t0) / perLevel).toFixed(0) + ' ms per task, longest ' + worst + ' ms');
  }
}

check(Object.keys(shapes).length >= 3, 'the "Edge orientation" task should have various solution shapes (' + JSON.stringify(shapes) + ')');
check(frames.RU >= perLevel && frames.FU >= perLevel, 'step 3 should alternate between R, U and F, U moves (' + JSON.stringify(frames) + ')');

// 7) guides
for (const id in SD.GUIDES) check(SD.GUIDES[id].length > 200 && !/undefined|NaN|null/.test(SD.GUIDES[id]), 'guide ' + id + ' is empty or has holes');
check(P.UFR === 0, 'unexpected piece numbering');

console.log(fails ? 'FAILURES: ' + fails : 'all OK');
process.exitCode = fails ? 1 : 0;
