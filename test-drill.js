// Test of the commutator drill: node test-drill.js
const C = require('./cube.js');
const D = require('./drill.js');
const { POS, FACES, NAMES } = C;

let fails = 0;
const check = (ok, msg) => {
  if (!ok && fails++ < 20) console.log('FAIL: ' + msg);
};

const t0 = Date.now();
const pool = D.build();
console.log('pool: ' + pool.length + ' cases in ' + (Date.now() - t0) + ' ms');
for (const lv of D.LEVELS) {
  console.log('  ' + lv.label + ': ' + pool.filter(lv.test).length);
  check(pool.filter(lv.test).length >= 10, 'level ' + lv.label + ' has too few cases');
}
// only the corners left after step 3 get scrambled: the four top ones and DFR
const LOOSE = ['UFR', 'UFL', 'UBL', 'UBR', 'DFR'];
for (const c of pool) {
  for (let p = 0; p < C.N; p++) check(c.st[p] === 0 || LOOSE.includes(NAMES[p]), 'a case moves piece ' + NAMES[p] + ', which is done after step 3');
}
check(pool.filter((c) => c.kind === 'cycle3').length === 180 && pool.filter((c) => c.kind === 'twist2').length === 20, 'expected 180 3-cycles and 20 pairs of twisted corners');
check(pool.filter((c) => c.kind === 'twist3').length === 20, 'expected 20 triples of corners twisted the same way');
const twistOf = (st, p) => C.TWIST[p * 24 + st[p]];
const t3 = { moves: 0, setup: 0, n: 0 };

const { locate } = D._internal;
const orders = { insertion: 0, turn: 0 };
for (const c of pool) {
  const name = c.kind + ' ' + Array.from(c.st.slice(0, 8)).join(',');
  const info = D.analyze(c);
  // both the sample solution and its bracket notation solve the case
  check(C.isSolved(C.applyAlg(c.st.slice(), info.moves.map((x) => x.m))), name + ': the solution does not solve it');
  check(C.isSolved(C.applyAlg(c.st.slice(), D.parseNotation(info.notation))), name + ': the notation ' + info.notation + ' does not solve it');
  // the scramble applied to a solved cube produces exactly this case
  check(C.stateOfAlg(info.scramble).every((x, i) => x === c.st[i]), name + ': the scramble does not match');
  const expected = c.kind === 'twist3' ? 5 : c.setup ? 6 : 5;
  check(info.hints.length === expected, name + ': number of hints ' + info.hints.length);
  for (const h of info.hints) check(!/undefined|NaN|\?/.test(h.html.replace(/Does it work without a setup\?/, '')), name + ': hole in the text – ' + h.title);

  if (c.kind === 'cycle3') {
    orders[info.insFirst ? 'insertion' : 'turn']++;
    const [s1, s2, s3] = info.marks;
    // the sticker cycle 1 → 2 → 3 → 1: a sticker's target square is exactly where the next one is now
    const cyc = [[s1, s2], [s2, s3], [s3, s1]];
    for (const [x, y] of cyc) {
      const l = locate(c.st, y);
      check(l.slot === x.piece && l.on === x.face, name + ': sticker ' + x.n + ' does not belong in the position of ' + y.n);
    }
    // after the setup: 2 and 3 on the working face, 1 in the opposite layer pointing sideways
    const v = C.applyAlg(c.st.slice(), info.S);
    const Wb = (info.W + 3) % 6;
    check(locate(v, s2).on === info.W && locate(v, s3).on === info.W, name + ': stickers 2, 3 are not on the working face');
    const l1 = locate(v, s1);
    check(NAMES[l1.slot].includes(FACES[Wb]) && l1.on !== Wb && l1.on !== info.W, name + ': sticker 1 is not in the opposite layer pointing sideways');
    // the quick rule from the guide: the only position you can't insert into is the one on the same side face as sticker 1, but diagonally across from it
    const g2 = locate(v, s2).slot;
    const above = NAMES[g2].split('').every((ch) => ch === FACES[info.W] || NAMES[l1.slot].includes(ch));
    const blocked = NAMES[g2].includes(FACES[l1.on]) && !above;
    check(blocked === !info.insFirst, name + ': the rule about the unreachable position does not match the order of the parts');
    if (!info.insFirst) {
      // the hint claims that sticker 1 can't be inserted straight into the position of sticker 2 in three moves – verify by brute force
      const goal = locate(v, s2);
      for (let x = 0; x < 18; x++) {
        for (let y = 0; y < 18; y++) {
          const w = C.applyAlg(v.slice(), [x, y, C.invertMove(x)]);
          const l = locate(w, s1);
          if (l.slot !== goal.slot || l.on !== goal.on) continue;
          let clean = true;
          for (let p = 0; p < C.N; p++) {
            const before = POS[p * 24 + v[p]];
            if (NAMES[before].includes(FACES[info.W]) && before !== goal.slot && w[p] !== v[p]) clean = false;
          }
          check(!clean, name + ': inserting into position 2 works with the moves ' + C.algToString([x, y, C.invertMove(x)]));
        }
      }
    }
  } else if (c.kind === 'twist3') {
    t3.n++;
    t3.moves += info.moves.length;
    t3.setup += c.setup;
    const tw = info.bad.map((p) => twistOf(c.st, p));
    check(info.bad.length === 3 && tw[0] > 0 && tw.every((x) => x === tw[0]), name + ': these are not three corners twisted the same way');
    // after the first commutator exactly two corners twisted in opposite directions are left
    const mid = C.applyAlg(c.st.slice(), c.found[0].moves.map((x) => x.m));
    const left = [];
    for (let p = 0; p < C.N; p++) if (mid[p] !== 0) left.push(p);
    check(left.length === 2 && POS[left[0] * 24 + mid[left[0]]] === left[0] && twistOf(mid, left[0]) + twistOf(mid, left[1]) === 3, name + ': the first commutator did not leave two twisted corners');
    check(mid.every((x, i) => x === c.mid[i]) && mid[c.first[0]] === 0, name + ': the first commutator did not solve the corner it was supposed to');
    // the second commutator finishes them; every move tag has a label
    check(C.isSolved(C.applyAlg(mid, c.found[1].moves.map((x) => x.m))), name + ': the second commutator does not solve it');
    for (const x of info.moves) for (const tg of x.tag.split('+')) check(!!info.tagLabels[tg], name + ': tag ' + tg + ' has no label');
    check(info.moves.some((x) => /#2/.test(x.tag)) && info.moves.some((x) => !/#2/.test(x.tag)), name + ': the tags of one of the commutators are missing');
  } else {
    // after the setup both twisted corners are in the working layer
    const v = C.applyAlg(c.st.slice(), info.S);
    for (const p of info.bad) check(NAMES[POS[p * 24 + v[p]]].includes(FACES[info.W]), name + ': a twisted corner outside the working layer');
  }
}
console.log('order of the parts in 3-cycles:', orders);
console.log('three twisted corners: avg ' + (t3.moves / t3.n).toFixed(1) + ' moves, avg ' + (t3.setup / t3.n).toFixed(2) + ' setup moves');

// bracket notation
const eq = (a, b) => C.algToString(D.parseNotation(a)) === b;
check(eq("[R' D' R, U2]", "R' D' R U2 R' D R U2"), 'commutator');
check(eq("[R : [R' D' R, U]]", "R R' D' R U R' D R U' R'"), 'setup + commutator');
check(eq("(R U)2 F’", "R U R U F'"), 'repetition and a typographic apostrophe');
for (const bad of ['[R U', '[R U]', 'R x', '(R U)9']) {
  let threw = false;
  try {
    D.parseNotation(bad);
  } catch (e) {
    threw = true;
  }
  check(threw, 'the notation “' + bad + '” should have ended with an error');
}

console.log(fails ? 'FAILURES: ' + fails : 'all good');
process.exitCode = fails ? 1 : 0;
