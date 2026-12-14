// Solver test: node test.js [number of scrambles] [match]
// "match" = the colors between the squares match right away; otherwise the squares are parked in a best-fit position (Heise)
const C = require('./cube.js');
const S = require('./solver.js');

const count = parseInt(process.argv[2] || '200', 10);
S.setMatch(process.argv[3] === 'match');
console.log('squares: ' + (S.match() ? 'matching colors' : 'best fit'));

let t0 = Date.now();
S.init();
console.log('init: ' + (Date.now() - t0) + ' ms');

const sums = [0, 0, 0, 0, 0];
const perStep = {};
let worstMs = 0;
let worstTotal = 0;
let totalMs = 0;
const kinds = {};
for (let i = 0; i < count; i++) {
  const scr = C.randomScramble(25);
  t0 = Date.now();
  let res;
  try {
    res = S.solve(scr);
  } catch (e) {
    console.log('ERROR for scramble ' + C.algToString(scr) + ': ' + e.message);
    process.exitCode = 1;
    continue;
  }
  const ms = Date.now() - t0;
  totalMs += ms;
  if (ms > worstMs) worstMs = ms;
  // independent check: scramble + all solution moves = solved cube
  const all = scr.concat(...res.steps.map((s) => s.moves.map((x) => x.m)));
  if (!C.isSolved(C.stateOfAlg(all))) {
    console.log('NOT SOLVED: ' + C.algToString(scr));
    process.exitCode = 1;
  }
  for (const s of res.steps) {
    sums[s.group] += s.moves.length;
    const key = s.title.replace(/ – .*/, '').replace(/^Square \d$/, 'Square');
    perStep[key] = (perStep[key] || 0) + s.moves.length;
  }
  const last = res.steps[res.steps.length - 1];
  kinds[last.title] = (kinds[last.title] || 0) + 1;
  sums[0] += res.total;
  if (res.total > worstTotal) worstTotal = res.total;
  if (ms > 1500) console.log('slow (' + ms + ' ms, ' + res.nodes + ' nodes): ' + C.algToString(scr));
}
console.log('scrambles: ' + count);
console.log('average total moves: ' + (sums[0] / count).toFixed(1) + ', worst: ' + worstTotal);
for (let g = 1; g <= 4; g++) console.log('  step ' + g + ': ' + (sums[g] / count).toFixed(1));
console.log('average time: ' + (totalMs / count).toFixed(0) + ' ms, worst: ' + worstMs + ' ms');
console.log(kinds);
const st = S._internal.stats;
console.log('step 3: the first pair stayed together while building the second in ' + st.keptB + ' of ' + count + ' cases; pair 3-cycles in the placing (0, 1, 2, 3): ' + st.cycles.join(', '));
