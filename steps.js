/*
 * Practice for steps 1–3 of the Heise method: the task (cube state), the goal, a sample solution from the solver and graded hints.
 * A task has the same shape as a commutator breakdown in drill.js, so trainer.js handles it the same way.
 */
(function (root) {
  'use strict';
  const isNode = typeof module !== 'undefined' && module.exports;
  const C = isNode ? require('./cube.js') : root.Cube;
  const S = isNode ? require('./solver.js') : root.HeiseSolver;
  const { FACES, NAMES, POS, GOOD, TWIST, NORMALS, ROT, N, INDEX: P } = C;
  const I = S._internal;
  const { SQUARES, squareTurn, nextSquares, fitsNow, F2L, LOOSE_EDGES, LOOSE_CORNERS, PAIRS } = I;
  const { incorrectEdges, eoGoal, columnEdge, orientEdges, frameNote, shortestStep2, edgeColors } = I;
  const { COL, pos, pc, slotName, alg, joinAnd, movesWord, frameWords } = I.text;
  const M = I.mirror;

  const TOPICS = [
    {
      id: 'squares', label: '1 · Squares', levels: [
        { id: 'sq1', label: 'Square 1' },
        { id: 'sq2', label: 'Square 2 (inner)' },
        { id: 'sq3', label: 'Square 3' },
        { id: 'sq4', label: 'Square 4' },
        { id: 'sqAll', label: 'All four' },
      ],
    },
    {
      // fit: only when the squares are parked in a best-fit position (not with "Match colors between squares")
      id: 'orient', label: '2 · Align & edges', matchLabel: '2 · Edges', levels: [
        { id: 'align', label: 'Aligning the squares', fit: true },
        { id: 'swap', label: 'Simple swap' },
        { id: 'criss', label: 'Criss/cross' },
        { id: 'eo', label: 'Edge orientation' },
        { id: 'both', label: 'Whole step', fit: true },
      ],
    },
    {
      id: 'pairs', label: '3 · Pairs & edges', levels: [
        { id: 'pair1', label: 'First pair' },
        { id: 'pair2', label: 'Second pair' },
        { id: 'place1', label: 'One 3-cycle' },
        { id: 'place2', label: 'Two 3-cycles' },
        { id: 'all3', label: 'Whole step' },
      ],
    },
  ];

  // ---------- helpers ----------
  const rnd = (n) => (Math.random() * n) | 0;
  const shuffle = (list) => {
    const a = list.slice();
    for (let i = a.length - 1; i > 0; i--) {
      const j = rnd(i + 1);
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  };
  const statesAt = (p, slot) => {
    const out = [];
    for (let s = 0; s < 24; s++) if (POS[p * 24 + s] === slot) out.push(s);
    return out;
  };
  // parity of a permutation: piece from[i] sits at position to[i]
  const parity = (from, to) => {
    const seen = new Set();
    let odd = 0;
    for (let i = 0; i < from.length; i++) {
      if (seen.has(i)) continue;
      let len = 0;
      for (let j = i; !seen.has(j); j = from.indexOf(to[j])) {
        seen.add(j);
        len++;
      }
      odd ^= (len - 1) & 1;
    }
    return odd;
  };
  const mv = (step) => step.moves.map((x) => x.m);
  const apply = (st, moves) => C.applyAlg(Uint8Array.from(st), moves);
  const pieceAt = (st, slot) => {
    for (let p = 0; p < N; p++) if (POS[p * 24 + st[p]] === slot) return p;
    return -1;
  };
  const faceOfVec = (v) => NORMALS.findIndex((n) => n[0] === v[0] && n[1] === v[1] && n[2] === v[2]);
  // which face the sticker with home face f points at, for a piece in state s
  const facing = (s, f) => faceOfVec(C.mvec(ROT[s], NORMALS[f]));
  const where = (p, st) => pc(p) + ' – now at position ' + pos(slotName(p, st));
  const joinOr = (items) => (items.length <= 1 ? items.join('') : items.slice(0, -1).join(', ') + ' or ' + items[items.length - 1]);
  const plural = (n, one, many) => n + ' ' + (n === 1 ? one : many);

  // The first two layers minus the FR column are done; the remaining 5 corners and 5 edges are random.
  // bad = number of edges that are wrong for R, U moves (even); null = 0, 2 or 4 with equal weight; 'any' = every orientation equally likely.
  function randomLoose(bad) {
    const st = C.solved();
    const cs = shuffle(LOOSE_CORNERS);
    const es = shuffle(LOOSE_EDGES);
    if (parity(LOOSE_CORNERS, cs) !== parity(LOOSE_EDGES, es)) [es[0], es[1]] = [es[1], es[0]];
    let tw = 0;
    LOOSE_CORNERS.forEach((p, i) => {
      const opts = statesAt(p, cs[i]);
      const s = i < 4 ? opts[rnd(3)] : opts.find((x) => (tw + TWIST[p * 24 + x]) % 3 === 0);
      tw += TWIST[p * 24 + s];
      st[p] = s;
    });
    let flip;
    if (bad === 'any') {
      flip = [0, 1, 2, 3].filter(() => rnd(2));
      if (flip.length % 2) flip.push(4);
    } else {
      flip = shuffle([0, 1, 2, 3, 4]).slice(0, bad == null ? 2 * rnd(3) : bad);
    }
    LOOSE_EDGES.forEach((e, i) => {
      st[e] = statesAt(e, es[i]).find((x) => !!GOOD[e * 24 + x] === !flip.includes(i));
    });
    return st;
  }

  // ---------- step 1: squares ----------
  const sqName = (q) => (q.outer
    ? COL[q.face].m + ' square (' + q.names.map(pos).join(', ') + ')'
    : 'inner ' + COL[q.face].m + ' square (edge ' + pos(q.names[0]) + ')');
  // Finished squares are parked in a best-fit position (Heise): they sit together as a block – an outer square, a 2×2×2 block,
  // a 2×2×3 block, all four – but the colors between the squares don't have to match until step 2.
  // With "Match colors between squares" only the solved position counts: every block is built in its final place.
  //
  // The method doesn't say where the free column is: turn the whole cube and any bottom corner can be the one left
  // for last. The sample solutions keep the column at the front right, but what the user builds counts with the column
  // at any corner. A view is the cube turned about its vertical axis; the solver's tests are run on each view.
  const VIEWS = [0, 1, 2, 3].map((k) => {
    if (!k) return { k, state: (st) => st, square: (q) => q };
    const g = C.FACE_ROT[FACES.indexOf('U')][k - 1];
    let inv = 0;
    while (C.MUL[g * 24 + inv] !== 0) inv++;
    const img = NAMES.map((_, p) => POS[p * 24 + g]); // where the turn takes piece p's home
    const faceImg = NORMALS.map((nv) => {
      const v = C.mvec(ROT[g], nv);
      return NORMALS.findIndex((x) => x[0] === v[0] && x[1] === v[1] && x[2] === v[2]);
    });
    return {
      k,
      state: (st) => {
        const out = new Uint8Array(N);
        for (let p = 0; p < N; p++) out[img[p]] = C.MUL[C.MUL[g * 24 + st[p]] * 24 + inv];
        return out;
      },
      // a square of the view as it is called on the real cube
      square: (q) => {
        const pieces = q.pieces.map((p) => img.indexOf(p));
        return { outer: q.outer, face: FACES[faceImg.indexOf(FACES.indexOf(q.face))], names: pieces.map((p) => NAMES[p]), pieces };
      },
    };
  });
  // the largest block built in some view: { ids, ks, debt, view, squares (named as on the real cube) }
  function fitAny(st, least) {
    for (let n = 4; n >= (least || 1); n--) {
      for (const view of VIEWS) {
        const f = fitsNow(view.state(st), n);
        if (f) return Object.assign(f, { view, squares: f.ids.map((id) => view.square(SQUARES[id])) });
      }
    }
    return null;
  }
  // all eight outer squares – two side faces for each of the four bottom corners
  const OUTER = (() => {
    const seen = new Set();
    const out = [];
    for (const view of VIEWS) {
      for (const q of SQUARES.filter((x) => x.outer)) {
        const real = view.square(q);
        const key = real.pieces.slice().sort((a, b) => a - b).join(',');
        if (!seen.has(key)) {
          seen.add(key);
          out.push({ view, q, real });
        }
      }
    }
    return out;
  })();
  // Is a block of the given level (0 = one outer square … 3 = all four squares) built?
  const hasFit = (st, level) => !!fitAny(st, level + 1);
  function squaresStatus(st) {
    const match = S.match();
    const f = fitAny(st);
    const sq = f ? f.squares : [];
    const n = sq.length;
    let h;
    if (!n) h = match ? 'No square in its final place yet.' : 'No square built yet.';
    else if (n === 1) h = 'Built: the ' + sqName(sq[0]) + (f.ks[0] ? ', still turned at its center.' : ', in its final place.');
    else if (n < 4) {
      h = 'Built: a ' + (n === 2 ? '2×2×2' : '2×2×3') + ' block (' + joinAnd(sq.map(sqName)) + ')' +
        (f.debt ? '. The colors between the squares don\'t match yet – that\'s fine until step 2.' : ', in its final place.');
    } else {
      const turned = f.ks.filter((k) => k > 0).length;
      h = 'All four squares are built' + (turned ? '; ' + (turned === 1 ? 'one is' : turned + ' are') + ' still turned.' : ' and in their final places.');
    }
    // what holds together at its center but isn't part of the block yet
    const used = new Set([].concat(...sq.map((q) => q.pieces)));
    const loose = OUTER.filter((o) => squareTurn(o.q, o.view.state(st)) >= 0 && !o.real.pieces.some((p) => used.has(p))).map((o) => o.real);
    if (loose.length && n < 4) h += (match ? ' Holding together but not in place yet: the ' : ' Holding together but not fitted to it: the ') + joinAnd(loose.map(sqName)) + '.';
    // built around another free column than the sample solutions use
    if (f && f.view.k) {
      const all = new Set([].concat(...sq.map((q) => q.pieces)));
      if (all.has(P.DFR)) h += ' (It uses the front-right corner, which the sample solutions always leave for the free column. That\'s fine: turn the whole cube and the column is at another corner.)';
    }
    return h;
  }

  const squareHow = () => '<p>An outer square is built in three stages: a <b>corner + edge pair</b>, the <b>second edge to the center</b>, and <b>joining</b> the two. ' +
    'In each stage, first <b>align</b> the pieces – set them up so that a single move joins them – and then join them with that move. ' +
    (S.match()
      ? 'When the finished square still sits turned at its center, a last turn of its face drops it <b>into place</b>. Here the colors have to match: every square goes straight into its final place.</p>'
      : 'When the finished square doesn\'t sit against the block yet, turn the faces to <b>fit</b> it. Only the shape matters: the colors between the squares don\'t have to match yet.</p>');
  const SQUARE_KEEP = '<p>Move what\'s already built only with a layer that contains all of it. When a finished piece is in the way, move it aside and bring it back after the move.</p>';
  const stageList = (stages, withMoves) => '<ol>' + stages.map((s) => '<li>' + (withMoves ? (s.moves.length ? alg(s.moves) + ' – ' : '') + s.note : s.plan) + '</li>').join('') + '</ol>';
  const FIT_HOW = '<p>A 2×2×2 block and a 2×2×3 block each have just two best-fit positions. When the squares are neighbors in the solved cube, one of the two is the solved position; ' +
    'in the other one the colors between the squares are off. Take whichever is closer; step 2 aligns the squares.</p>';
  // what the cube looks like after the sample build of a square
  function fitNote(stage, step) {
    const f = step.fit;
    if (stage === 0) return step.turn ? 'The square holds together at its center; it\'s still turned, which is fine for now.' : 'The square sits right in its final place.';
    if (stage < 3) {
      const block = stage === 1 ? '2×2×2 block' : '2×2×3 block';
      return f.debt
        ? 'The squares now sit together as a ' + block + '; the colors between them don\'t match yet. Step 2 straightens that out.'
        : 'The squares now form a ' + block + ', already in its final place.';
    }
    const turned = f.ks.filter((k) => k > 0).length;
    return turned ? 'All four squares are built; ' + (turned === 1 ? 'one is' : turned + ' are') + ' still turned and step 2 aligns ' + (turned === 1 ? 'it.' : 'them.') : 'All four squares are in their final places.';
  }

  function buildSquare(stage) {
    const scr = C.randomScramble(22);
    const base = C.stateOfAlg(scr);
    const res = S.solveState(base, { maxSteps: stage + 1 });
    let start = base;
    for (let i = 0; i < stage; i++) start = apply(start, mv(res.steps[i]));
    const step = res.steps[stage];
    const moves = mv(step);
    // the task is done once a block of this size is built – any one, in any best-fit position
    if (!moves.length || hasFit(start, stage)) return null;
    const match = S.match();
    const q = SQUARES[step.square];
    const built = res.steps.slice(0, stage).map((s) => SQUARES[s.square]);
    const stages = step.stages;
    const back = ' You may temporarily break what\'s built or turn it with a face, but at the end ';
    const ex = {
      kind: 'step',
      title: 'Square ' + (stage + 1) + (q.outer ? '' : ' – inner'),
      task: (match ? [
        'Build the first square in its final place: a yellow corner and two edges at a side center, with all their colors matching the centers around them. Any of the four yellow corners will do. ' +
          'An edge alone at its center isn\'t enough: that\'s an inner square, and its turn comes second.',
        'The first square is in place. Add the inner square – the bottom (yellow) edge its corner still misses – so that the two make a solved 2×2×2 block.' + back + 'the whole block must be solved.',
        'A 2×2×2 block is solved. Build another outer square next to it to get a solved 2×2×3 block.' + back + 'the whole 2×2×3 block must be solved.',
        'A 2×2×3 block is solved. Build the last square.' + back + 'the first two layers minus the front-right column must be solved.',
      ] : [
        'Build the first square: bring a yellow corner and two edges to a side center so that they touch with matching colors. Any of the four yellow corners will do. It doesn\'t have to be in its final place – it\'s enough that it holds together at its center. ' +
          'An edge alone at its center isn\'t enough: that\'s an inner square, and its turn comes second.',
        'The first square is built. Add an inner square – a bottom (yellow) edge attached to its own center – and fit the two together as a 2×2×2 block. ' +
          'Their colors don\'t have to match each other yet.' + back + 'both must hold together and sit side by side as a block.',
        'A 2×2×2 block is built. Build another outer square and fit it against the block so that all three sit together as a 2×2×3 block. ' +
          'The colors between the squares don\'t have to match yet.' + back + 'the whole 2×2×3 block must hold.',
        'A 2×2×3 block is built. Build the last square.' + back + 'all four squares must hold together and fit: a few face turns must be enough to align them.',
      ])[stage],
      start,
      scramble: scr.concat(...res.steps.slice(0, stage).map(mv)),
      realNote: stage === 0 ? 'This is a random scramble; it doesn\'t give the solution away.' : 'This is a random scramble followed by the sample build of the previous squares.',
      isDone: (st) => hasFit(st, stage),
      status: squaresStatus,
      hints: [],
    };
    let h = '';
    if (built.length) h += '<p>Finished squares: ' + joinAnd(built.map(sqName)) + '.</p>';
    h += q.outer
      ? '<p>The sample solution builds the square at the ' + COL[q.face].gen + ' center (face ' + pos(q.face) + ') from these pieces:</p>'
      : '<p>The sample solution brings this edge to the ' + COL[q.face].gen + ' center (face ' + pos(q.face) + '):</p>';
    h += '<ul>' + q.pieces.map((p) => '<li>' + where(p, start) + '</li>').join('') + '</ul>';
    if (!q.outer) {
      h += '<p>It\'s highlighted on the cube. ' + (built[0].names[0].includes(q.face)
        ? 'It\'s the bottom edge that corner ' + pos(built[0].names[0]) + ' of the first square still misses – with it the two squares can make a 2×2×2 block.'
        : 'In the solved cube it isn\'t a neighbor of the first square: it lies across the free column. But the first square, turned with its face, fits against it as a 2×2×2 block all the same; ' +
          'the colors between the two stay off until step 2. Here that takes fewer moves than the edge the square\'s corner still misses.') + '</p>';
    } else {
      h += '<p>They\'re highlighted on the cube. ' + [
        'There are eight possible squares: each of the four yellow corners at either of its two side centers. The sample solutions always leave the front-right corner for the free column, ' +
          'so they choose among the six squares without it – the one that comes out shortest when built in stages. Any other square counts too, also the two with the front-right corner: ' +
          'turn the whole cube and the free column is at another corner.',
        '',
        nextSquares(built.map((b) => b.id)).length > 1
          ? 'Two squares could extend the block to 2×2×3; this one takes fewer moves.'
          : 'It\'s the only square that extends the block to 2×2×3.',
        'It\'s the last one missing.',
      ][stage] + '</p>';
    }
    ex.hints.push({ title: 'Which square', html: h, highlight: q.pieces.slice() });
    if (q.outer) {
      ex.hints.push({
        title: 'Build plan',
        html: squareHow() + (stage && !match ? FIT_HOW : '') + '<p>The sample solution goes like this:</p>' + stageList(stages, false) + SQUARE_KEEP,
        highlight: q.pieces.slice(),
      });
    }
    return finish(ex, stages.filter((s) => s.moves.length), stageList(stages, true) + '<p>' + fitNote(stage, step) + '</p>');
  }

  function buildSquaresAll() {
    const scr = C.randomScramble(22);
    const start = C.stateOfAlg(scr);
    const res = S.solveState(start, { maxSteps: 4 });
    const steps = res.steps.slice(0, 4);
    if (hasFit(start, 0) || steps.some((s) => !s.moves.length)) return null;
    const ex = {
      kind: 'step',
      title: 'Four squares',
      task: 'Build all four squares around yellow: an outer square, the inner one that makes a 2×2×2 block with it, another outer one for a 2×2×3 block, and the last outer one. ' +
        (S.match()
          ? 'Put each square straight into its final place; the result is the first two layers minus the front-right column.'
          : 'Park each finished square snugly against the others; the colors between the squares don\'t have to match until step 2.'),
      start,
      scramble: scr,
      realNote: 'This is a random scramble; it doesn\'t give the solution away.',
      isDone: (st) => hasFit(st, 3),
      status: squaresStatus,
      hints: [],
    };
    ex.hints.push({
      title: 'Order of the squares',
      html: '<p>The sample solution builds the squares in this order:</p><ol>' + steps.map((s) => '<li>' + sqName(SQUARES[s.square]) + '</li>').join('') + '</ol>' +
        '<p>Each of the three bottom-layer corners (all except the front-right one) gets its own outer square, at one of the two side faces it belongs to; the inner square is the bottom edge on the face that\'s left. ' +
        'The order makes the solved part grow as one block: a square, a 2×2×2 block, a 2×2×3 block, the first two layers minus the column. ' +
        'The inner square comes second: it\'s a single edge, and later you\'d have to work it around every finished square. ' +
        'Any other choice or order counts too, as long as all four squares end up ' + (S.match() ? 'in place' : 'fitting together') +
        ' – also with another corner left for the free column; the sample solutions just always keep it at the front right.</p>',
      highlight: SQUARES[steps[0].square].pieces.slice(),
    });
    let st = start;
    const parts = steps.map((s, i) => {
      const q = SQUARES[s.square];
      ex.hints.push({
        title: s.title.replace(/ \(.*/, ''),
        html: '<p>' + (i ? 'Once the previous squares are built as in the sample, the pieces sit like this:' : 'The pieces sit like this:') + '</p><ul>' +
          q.pieces.map((p) => '<li>' + where(p, st) + '</li>').join('') + '</ul>' + stageList(s.stages, true) + '<p>' + fitNote(i, s) + '</p>',
        highlight: q.pieces.slice(),
      });
      st = apply(st, mv(s));
      return { label: 'square ' + (i + 1) + (q.outer ? '' : ' (inner)'), moves: mv(s) };
    });
    return finish(ex, parts, '<ul>' + parts.map((p) => '<li>' + p.label + ': ' + alg(p.moves) + '</li>').join('') + '</ul>');
  }

  // ---------- step 2: aligning the squares and edge orientation ----------
  const SIDE = ['R', 'F', 'L', 'B'].map((f) => FACES.indexOf(f));
  const f2lDone = (st) => F2L.every((p) => st[p] === 0);
  // Heise's classification: an incorrect edge is a white edge in the top layer with white on the side; the edge in the column is neutral.
  const slotOf = (p, st) => NAMES[POS[p * 24 + st[p]]];
  const whiteSide = (e, st) => (GOOD[e * 24 + st[e]] ? 'at the front' : 'on the right'); // where the white is on a white edge in the column
  function eoStatus(st) {
    if (!f2lDone(st)) return 'The first two layers are out of place right now – they have to be back at the end.';
    const bad = incorrectEdges(st);
    const col = columnEdge(st);
    const colTxt = NAMES[col] === 'FR'
      ? 'The green-red edge is in the column' + (st[col] === 0 ? ' and sits correctly.' : ', but flipped.')
      : 'The column holds the ' + edgeColors(col) + ' edge with white ' + whiteSide(col, st) + ' (neutral).';
    const top = bad.filter((e) => e !== col);
    return (top.length ? 'Incorrect edges: ' + joinAnd(top.map((e) => edgeColors(e) + ' at ' + pos(slotOf(e, st)))) + '.' : 'No incorrect edge on top.') + ' ' + colTxt;
  }
  const EO_RULE = '<p>Look only at the <b>white stickers</b> on the edges:</p>' +
    '<ul><li><b>correct</b> – a white edge in the top layer with white facing up;</li>' +
    '<li><b>incorrect</b> – a white edge in the top layer with white on the side;</li>' +
    '<li><b>neutral</b> – the edge in the free column at the front right (position ' + pos('FR') + '), whichever way it\'s flipped.</li></ul>' +
    '<p>You\'re done when no incorrect edge is left on top. You don\'t have to watch the green-red edge: when it\'s on top it\'s neutral, and when it\'s in the column it sits correctly by itself as soon as every white edge on top has white facing up.</p>' +
    '<p>Correct and neutral edges can then be solved with just two faces – the top one and one side face. The edge in the column shows which: with white at the front, step 3 turns the right face; with white on the right, the front face.</p>';
  const EO_HOW = '<p>An edge isn\'t fixed by flipping it in place, but by <b>swapping it with the column</b>. Two maneuvers cover everything (per Heise):</p>' +
    '<p><b>Simple swap</b> – <span class="alg">R U R\'</span> with the right face, or <span class="alg">F\' U F</span> with the front face; the middle move can also be <span class="alg">U\'</span> or <span class="alg">U2</span>. ' +
    'The first move takes the edge out of the column up to the top, the middle one brings another edge into position and the third one puts that edge into the column.</p>' +
    '<ul><li>Turn the side face that the white in the column is <i>not</i> on: white at the front → right face, white on the right → front face. The edge then comes out with white facing up and is correct.</li>' +
    '<li>Put an incorrect edge into the column – there it\'s neutral. Use the middle move to bring it above the face you\'re turning (to position ' + pos('UR') + ' for the right face, to ' + pos('UF') + ' for the front face).</li>' +
    '<li>An incorrect edge that already sits right above that face before the maneuver just rides aside and comes back. You can only put away an edge from the other three positions.</li>' +
    '<li>The edge you put away has white on the opposite side from the previous one, so the next swap uses the other face. The swaps alternate like this, each fixing one incorrect edge.</li></ul>' +
    '<p><b>Criss/cross</b> – <span class="alg">F R\' F\' R</span>, mirrored <span class="alg">R\' F R F\'</span>. It cycles three edges around the free corner – the one above the front face (' + pos('UF') + '), the one above the right face (' + pos('UR') +
    ') and the one in the column – and flips each of them on the way. It\'s handy when the incorrect edges sit exactly at ' + pos('UF') + ' and ' + pos('UR') + ': it fixes both at once in 4 moves instead of two swaps in 6. ' +
    'Start with the face that the white in the column <i>is</i> on: white at the front → <span class="alg">F R\' F\' R</span>, white on the right → <span class="alg">R\' F R F\'</span>.</p>' +
    '<p>When two maneuvers follow each other and the first ends with the same face the second starts with, the moves merge (for example <span class="alg">R U R\'</span> + <span class="alg">R\' F R F\'</span> = <span class="alg">R U R2 F R F\'</span>).</p>';
  const shapeOf = (parts) => parts.filter((p) => p.kind !== 'turn').map((p) => p.kind).join('+');
  const partsHtml = (parts) => '<ol>' + parts.map((p) => '<li>' + alg(p.moves) + ' – ' + p.note + '</li>').join('') + '</ol>';
  const ALIGN_HOW = '<p>Each square holds together at the center of its face; it\'s just turned along with it. Turning that face brings it back into place – turn it so that the square\'s yellow stickers end up at the bottom.</p>' +
    '<p>But only turn a face when no piece of another square is sitting in it at that moment, or you\'ll tear that square apart. If it can\'t be done with one face, start with another.</p>';

  // randomly turned squares: F2L−1 plus each of the chosen side faces turned once
  function misaligned(loose, count) {
    for (let tries = 0; tries < 200; tries++) {
      const word = shuffle(SIDE).slice(0, count).map((f) => f * 3 + rnd(3));
      const st = apply(loose, word);
      if (fitsNow(st, 4, false)) return st;
    }
    return null;
  }
  const alignList = (res) => {
    const sq = res.steps.slice(0, 4).map((s) => SQUARES[s.square]);
    return mv(res.steps[4]).map((m) => sq.find((q) => q.f === C.faceOf(m)));
  };

  function buildAlign() {
    const start = misaligned(randomLoose('any'), 2 + rnd(2));
    if (!start) return null;
    const res = S.solveState(start, { match: false });
    if (res.steps.slice(0, 4).some((s) => s.moves.length) || res.steps[4].moves.length < 2) return null;
    const turned = alignList(res);
    const ex = {
      kind: 'step',
      title: 'Aligning the squares',
      task: 'All four squares hold together at their centers; they\'re just turned. Align them by turning the side faces to get the first two layers minus the front-right column.',
      start,
      scramble: C.invertAlg([].concat(...res.steps.map(mv))),
      realNote: 'This is the sample solution of the rest of the cube played backwards, so its ending gives away the solution to the task.',
      isDone: f2lDone,
      hints: [],
    };
    ex.hints.push({ title: 'How a square gets aligned', html: ALIGN_HOW });
    ex.hints.push({
      title: 'Which faces to turn',
      html: '<p>' + plural(turned.length, 'square is', 'squares are') + ' turned, and the sample solution brings them back in this order:</p><ol>' +
        turned.map((q) => '<li>' + sqName(q) + ' – face ' + pos(q.face) + '</li>').join('') + '</ol>',
      highlight: F2L.filter((p) => start[p] !== 0),
    });
    const moves = mv(res.steps[4]);
    return finish(ex, [{ label: 'aligning', moves }],
      '<ul>' + moves.map((m, i) => '<li>' + alg([m]) + ' – brings the ' + sqName(turned[i]) + ' home</li>').join('') + '</ul>');
  }

  // want: 'swap' = a single simple swap is enough, 'criss' = a single criss/cross, otherwise anything
  function buildOrient(want) {
    const start = randomLoose('any');
    if (eoGoal(start)) return null;
    const pre = orientEdges(start, want ? 5 : null);
    if (!pre || (want && shapeOf(pre.parts) !== want)) return null;
    const res = S.solveState(start);
    const step = res.steps.find((s) => s.kind === 'eo');
    const wrong = step.bad;
    const col = columnEdge(start);
    const names = { swap: 'simple swap', criss: 'criss/cross' };
    const ex = {
      kind: 'step',
      title: 'Edge orientation' + (want ? ' – ' + names[want] : ''),
      task: 'The first two layers minus the front-right column are done. Using U, R and F moves, get rid of the incorrect edges: no white edge in the top layer may have white on the side. Put the finished pieces back in place.' +
        (want ? ' Here a single ' + names[want] + ' is enough' + (step.parts.length > 1 ? ' after turning the top layer.' : '.') : ''),
      start,
      scramble: C.invertAlg([].concat(...res.steps.map(mv))),
      realNote: 'This is the sample solution of the rest of the cube played backwards, so its ending gives away the solution to the task.',
      isDone: eoGoal,
      status: eoStatus,
      hints: [],
    };
    ex.hints.push({ title: 'How to spot an incorrect edge', html: EO_RULE });
    ex.hints.push({
      title: 'Which ones are incorrect',
      html: '<p>' + plural(wrong.length, 'edge is', 'edges are') + ' incorrect (highlighted on the cube):</p><ul>' +
        wrong.map((e) => '<li>' + where(e, start) + '</li>').join('') + '</ul><p>' + eoStatus(start).replace(/^.*?\. /, '') + '</p>',
      highlight: wrong.concat(wrong.includes(col) ? [] : [col]),
    });
    ex.hints.push({
      title: 'Which maneuver',
      html: EO_HOW + '<p>Sample solution: ' + joinAnd(step.parts.map((p) => p.label + (p.kind === 'swap' ? (p.face === 'R' ? ' with the right face' : ' with the front face') : ''))) + '.</p>',
      highlight: wrong.concat(wrong.includes(col) ? [] : [col]),
    });
    return finish(ex, step.parts, partsHtml(step.parts) + '<p>' + frameNote(apply(start, mv(step))) + '</p>');
  }

  function buildStep2() {
    const start = misaligned(randomLoose('any'), 1 + rnd(3));
    if (!start) return null;
    const res = S.solveState(start, { match: false });
    const a = mv(res.steps[4]);
    const step = res.steps[5];
    const b = mv(step);
    if (res.steps.slice(0, 4).some((s) => s.moves.length) || !a.length || !b.length) return null;
    const mid = apply(start, a);
    const wrong = step.bad;
    const col = columnEdge(mid);
    const turned = alignList(res);
    const ex = {
      kind: 'step',
      title: 'Aligning the squares and edge orientation',
      task: 'All four squares hold together at their centers. Align them, then use U, R and F moves to get rid of the incorrect edges: no white edge in the top layer may have white on the side.',
      start,
      scramble: C.invertAlg([].concat(...res.steps.map(mv))),
      realNote: 'This is the sample solution of the rest of the cube played backwards, so its ending gives away the solution to the task.',
      isDone: eoGoal,
      status: (st) => (start.every((v, i) => st[i] === v) ? 'The squares hold together at their centers; they just aren\'t aligned yet.' : eoStatus(st)),
      hints: [],
    };
    ex.hints.push({
      title: 'First align the squares',
      html: ALIGN_HOW + '<p>The sample solution brings back ' + joinAnd(turned.map((q) => 'the ' + sqName(q) + ' with face ' + pos(q.face))) + '.</p>',
      highlight: F2L.filter((p) => start[p] !== 0),
    });
    ex.hints.push({ title: 'How to spot an incorrect edge', html: EO_RULE });
    ex.hints.push({
      title: 'Which ones are incorrect',
      html: '<p>After aligning the squares with ' + alg(a) + ', ' + plural(wrong.length, 'edge is', 'edges are') + ' incorrect:</p><ul>' +
        wrong.map((e) => '<li>' + where(e, mid) + '</li>').join('') + '</ul><p>' + eoStatus(mid).replace(/^.*?\. /, '') + '</p>',
      highlight: wrong.concat(wrong.includes(col) ? [] : [col]),
    });
    ex.hints.push({
      title: 'Which maneuver',
      html: EO_HOW + '<p>Sample solution: ' + joinAnd(step.parts.map((p) => p.label + (p.kind === 'swap' ? (p.face === 'R' ? ' with the right face' : ' with the front face') : ''))) + '.</p>',
      highlight: wrong.concat(wrong.includes(col) ? [] : [col]),
    });
    const parts = [{ label: 'aligning the squares', moves: a, note: 'aligns the squares' }].concat(step.parts);
    let html = partsHtml(parts) + '<p>' + frameNote(apply(mid, b)) + '</p>';
    // Heise also teaches doing both at once: turning a square also changes which edges are incorrect
    const joint = shortestStep2(start);
    if (joint && joint.length < a.length + b.length) {
      html += '<p>More experienced solvers do both at once, because turning a square also changes which edges are incorrect. Here it could be done in ' + movesWord(joint.length) + ': ' + alg(joint) +
        '. A solution like that takes trial and error to find, though; going part by part is the sure way.</p>';
    }
    return finish(ex, parts, html);
  }

  // ---------- step 3: pairs and edges ----------
  const FIXED = ['DFL', 'DBL', 'DF', 'DL', 'DB', 'FL', 'BL'].map((n) => P[n]);
  // The pieces outside the right and top layers are home and the edges are oriented for R, U moves. (The finished pieces DBR, DR, BR
  // may come apart temporarily while the pairs are built; a state for F, U moves is passed in mirrored.)
  function fixedOk(st) {
    for (const p of FIXED) if (st[p] !== 0) return false;
    for (let e = 8; e < N; e++) if (!GOOD[e * 24 + st[e]]) return false;
    return true;
  }
  const NORMAL = I.NORMAL_PAIRS.map((i) => PAIRS[i]);
  const joined = (st) => PAIRS.filter((p) => st[p.c] === st[p.e]);
  const joinedNormal = (st) => NORMAL.filter((p) => st[p.c] === st[p.e]);
  const pairName = (p) => 'corner ' + pos(NAMES[p.c]) + ' + edge ' + pos(NAMES[p.e]);
  const unitText = (s) => '<b class="pc">' + I.text.pos(NAMES[s.c]).replace(/<[^>]+>/g, '') + '+' + I.text.pos(NAMES[s.e]).replace(/<[^>]+>/g, '') + '</b>';
  // two normal pairs and everything else in place: the loose pieces then sit in units
  const twoPairs = (st) => fixedOk(st) && f2lDone(st) && joinedNormal(st).length >= 2;
  const placed = (st) => {
    for (let p = 8; p < N; p++) if (st[p] !== 0) return false;
    return I.cornerCase(st).bad.length <= 3;
  };
  const pairsStatus = (level) => (st) => {
    if (placed(st)) return 'All the edges and the corners from the pairs are in place.';
    const fw = frameWords();
    if (level === 'place') {
      if (!f2lDone(st)) return 'The first two layers are out of place right now – they have to be back at the end.';
      const home = LOOSE_EDGES.filter((e) => st[e] === 0);
      const n = joinedNormal(st).length;
      return (home.length ? 'In place: ' + joinAnd(home.map((e) => 'edge ' + pos(NAMES[e]))) + '.' : 'No loose edge is in place yet.') +
        (n < 2 ? ' Careful, ' + (n === 1 ? 'only one normal pair is joined.' : 'no normal pair is joined.') : '');
    }
    const out = [];
    if (!fixedOk(st)) out.push('The finished pieces outside the ' + fw.acc + ' and the top layer are out of place right now – pairs are built with ' + fw.face + ' and U moves only.');
    const j = joined(st);
    out.push(j.length
      ? 'Joined pairs: ' + joinAnd(j.map((p) => pairName(p) + (NORMAL.includes(p) ? '' : ' (inverted, doesn\'t count)'))) + '.'
      : 'No pair is joined yet.');
    if (joinedNormal(st).length >= (level === 'pair1' ? 1 : level === 'pair2' ? 2 : 9) && fixedOk(st) && !f2lDone(st)) out.push('Now put the ' + fw.acc + ' back in place.');
    return out.join(' ');
  };
  const PAIR_WHAT = '<p>A <b>pair</b> is a corner and an edge that belong together – they\'re neighbors on the solved cube – and touch with matching colors. A joined pair then travels as a single piece.</p>';
  const PAIR_HOW = '<p>A pair is always joined by a single move: one piece stays put and the other one comes to it. So think that last move through first. Right before it, the corner and the edge must be in different layers – one in the layer you\'re about to turn, the other outside it – placed so that they meet with matching colors. The moves before that just set up this position.</p>';
  const KEEP = '<p>A finished pair doesn\'t come apart as long as you only turn a layer that contains all of it or none of it.</p>';
  // Texts that depend on which side face is being turned (written only when the task is built).
  const normalWhat = () => {
    const fw = frameWords();
    const r = fw.face === 'R';
    return '<p>A <b>normal pair</b> is one that an ' + fw.face + ' move can tuck into the free column. Each corner has exactly one such edge: ' +
      joinAnd(I.UNIT_SLOTS.map(unitText)) + '. Here\'s how to tell on the cube: when you turn a pair in the top layer so that its corner is at the front right (at ' + pos('UFR') +
      '), its edge is ' + (r ? 'on the right' : 'at the front') + ' (at ' + pos('UR') + '), not ' + (r ? 'at the front' : 'on the right') + '.</p>' +
      '<p>The other possible way to join the same corner is an <b>inverted pair</b>. It\'s harder to place, so it isn\'t built here.</p>';
  };
  const unitsWhat = () => '<p>With two normal pairs, treat the loose pieces as five corner + edge <b>units</b>: the column ' + unitText(I.UNIT_SLOTS[0]) + ' and four positions on top (' +
    I.UNIT_SLOTS.slice(1).map(unitText).join(', ') + '). Two of the units are your pairs. In the other three, track only the edge; the corner next to it rides along, and it doesn\'t matter which one it is.</p>' +
    '<p>A U move shifts the four top units around. So on top, the right order is all you need – you turn the top face into place at the end.</p>';
  const cycleHow = () => {
    const fw = frameWords();
    const a = (t) => alg(C.parseAlg(t));
    const s1 = unitText(I.UNIT_SLOTS[1]);
    return '<p>A <b>pair 3-cycle</b> cycles three units and leaves the other two alone. It\'s a commutator in four parts:</p>' +
      '<ol><li>' + a("B R B'") + ' takes the unit out of the column to position ' + s1 + '. Whatever was there gets parked at the bottom for a moment. The ' + (fw.face === 'R' ? 'back' : 'left') +
      ' face moves corner ' + pos('UBR') + ' out of the way while this happens, so nothing else on top changes.</li>' +
      '<li>' + a('U') + ', ' + a("U'") + ' or ' + a('U2') + ' brings a different unit to position ' + s1 + '.</li>' +
      '<li>' + a("B R' B'") + ' drops it into the column and brings the parked unit back up.</li>' +
      '<li>The opposite U move restores the top face.</li></ol>' +
      '<p>The result: the unit from the column is at position ' + s1 + ', the one from there sits where the third one came from, and the third one is in the column. ' +
      'The opposite direction is the same thing in this order: a U move, ' + a("B R B'") + ', the opposite U move, ' + a("B R' B'") + '.</p>';
  };
  const PLACE_PLAN = '<p>How to look for a solution:</p><ol>' +
    '<li>Is the right unit in the column and the order on top correct? Then all it takes is a top-face turn.</li>' +
    '<li>Otherwise, find two top units that are correct relative to each other and turn them home. If the other three can be cycled through the column, one 3-cycle is enough.</li>' +
    '<li>If not, it takes two: the first gets at least one unit home and sets up the rest for the second.</li></ol>' +
    '<p>Of the 120 possible unit arrangements, 4 need just a top-face turn, 48 need one 3-cycle, 64 need two and 4 need three.</p>';
  const unitList = (st) => '<ul>' + I.unitsOf(st).map((u, i) => {
    const k = I.UNIT_SLOTS.findIndex((s) => s.e === u.e);
    return '<li>' + I.unitPlace(i) + ': ' + I.unitName(u, st) + (k === i ? ' – home' : ' – goes ' + I.unitTo(k)) + '</li>';
  }).join('') + '</ul>';
  // which piece comes to the other one in the sample solution, and with which move
  function lastJoin(from, moves, pr) {
    if (!moves.length) return '';
    let n = moves.length;
    const isJoined = (k) => {
      const s = apply(from, moves.slice(0, k));
      return s[pr.c] === s[pr.e];
    };
    while (n > 1 && isJoined(n - 1)) n--;
    const last = moves[n - 1];
    const prev = apply(from, moves.slice(0, n - 1));
    const fl = FACES[C.faceOf(last)];
    const inLayer = (x) => slotName(x, prev).includes(fl);
    if (inLayer(pr.c) === inLayer(pr.e)) return '';
    return '<p>In the sample solution the pair is joined by the move ' + alg([last]) + ': it brings the ' + (inLayer(pr.c) ? 'corner to the edge' : 'edge to the corner') +
      (n < moves.length ? '. The remaining moves put the ' + frameWords().acc + ' back in place' : '') + '.</p>';
  }

  // Half of the tasks are mirrored: the edges are right for F and U moves instead of R and U. The task is built for the mirror image
  // (the texts are written already converted) and the state, moves and highlights are converted back.
  function buildPairs(level) {
    const mir = rnd(2) === 1;
    const ex = M.flipText(mir, () => (level === 'place1' || level === 'place2' ? buildPlaceRU(level === 'place1' ? 1 : 2) : buildPairsRU(level)));
    if (!ex) return null;
    ex.frame = mir ? 'FU' : 'RU';
    if (!mir) return ex;
    const inner = { isDone: ex.isDone, status: ex.status };
    ex.start = M.state(ex.start);
    ex.scramble = ex.scramble.map(M.move);
    ex.moves = ex.moves.map((x) => ({ m: M.move(x.m), tag: x.tag }));
    ex.sample = C.algToString(ex.moves.map((x) => x.m));
    ex.isDone = (st) => inner.isDone(M.state(st));
    if (inner.status) ex.status = (st) => M.flipText(true, () => inner.status(M.state(st)));
    for (const h of ex.hints) if (h.highlight) h.highlight = h.highlight.map((p) => M.piece[p]);
    return ex;
  }
  const REAL_NOTE = 'This is the sample solution of the rest of the cube played backwards, so its ending gives away the solution to the task.';
  const mergedNote = (parts) => {
    const all = I.cancelTagged([].concat(...parts.map((p) => p.moves.map((m) => ({ m })))));
    return all.length < parts.reduce((a, p) => a + p.moves.length, 0)
      ? '<p>Adjacent moves of the same face merge, so altogether it\'s ' + alg(all.map((x) => x.m)) + '.</p>'
      : '';
  };

  // Placing two normal pairs and three edges: a top-face turn and the given number of pair 3-cycles.
  function buildPlaceRU(cycles) {
    const base = randomLoose(0);
    const cands = I.step3Candidates(base).filter((cd) => cd.pl.cycles === cycles);
    if (!cands.length) return null;
    const cd = cands[rnd(cands.length)];
    const corners = I.cornerPlan(cd.end);
    if (!corners) return null;
    const start = cd.sB;
    const parts = I.unitPartNotes(start, cd.pl.parts);
    const all = [].concat(...parts.map((p) => p.moves));
    const units = LOOSE_EDGES.concat([cd.p.c, cd.q.c]);
    const ex = {
      kind: 'step',
      title: 'Placing – ' + (cycles === 1 ? 'one pair 3-cycle' : 'two pair 3-cycles'),
      task: 'Two normal pairs are joined: ' + [cd.p, cd.q].map((p) => pairName(p).replace(/<[^>]+>/g, '')).join(' and ') +
        '. Place both pairs and the three loose edges. Don\'t break the pairs along the way; only three corners may be left over for a commutator.',
      start,
      scramble: C.invertAlg(all.concat(corners.moves.map((x) => x.m))),
      realNote: REAL_NOTE,
      isDone: placed,
      status: pairsStatus('place'),
      hints: [],
    };
    ex.hints.push({ title: 'Units', html: unitsWhat() + '<p>Right now it looks like this:</p>' + unitList(start), highlight: units });
    ex.hints.push({ title: 'Plan', html: PLACE_PLAN + '<p>The sample solution goes like this:</p>' + stageList(parts, false), highlight: units });
    ex.hints.push({ title: 'How to do a pair 3-cycle', html: cycleHow(), highlight: [I.UNIT_SLOTS[0], I.UNIT_SLOTS[1]].reduce((a, s) => a.concat(I.unitsOf(start)[I.UNIT_SLOTS.indexOf(s)].e), []) });
    return finish(ex, parts, stageList(parts, true) + mergedNote(parts));
  }

  function buildPairsRU(level) {
    const fw = frameWords();
    const base = randomLoose(0);
    if (joinedNormal(base).length) return null;
    const res = S.solveState(base);
    const iA = res.steps.findIndex((s) => s.kind === 'eo') + 1; // the pairs follow the edge orientation
    const [sA, sB, sC] = res.steps.slice(iA, iA + 3);
    const a = mv(sA);
    const b = mv(sB);
    const c = mv(sC);
    const afterA = apply(base, a);
    const afterB = apply(afterA, b);
    const rest = (from) => C.invertAlg([].concat(...res.steps.slice(from).map(mv)));
    const frameTask = 'No edge is incorrect and the edge in the column has white ' + (fw.face === 'R' ? 'at the front' : 'on the right') + ', so the pairs can be built with ' + fw.face + ' and U moves alone. ';
    const first = '<p>First pair: ' + where(sA.pair.c, base) + '; ' + where(sA.pair.e, base) + '.</p>';
    const second = (st) => '<p>Second pair: ' + where(sB.pair.c, st) + '; ' + where(sB.pair.e, st) + '.</p>';
    const keepNote = sB.kept ? '' : '<p>This time the sample solution breaks the first pair for a moment because that\'s shorter; at the end it\'s joined again.</p>';
    const backNote = '<p>Finally, put the ' + fw.acc + ' back in place. The normal pairs then sit either in the column or in the top layer.</p>';
    const units = LOOSE_EDGES.concat(sC.pairs.map((p) => p.c));
    const ex = { kind: 'step', realNote: REAL_NOTE, hints: [] };
    let parts;
    let html;
    if (level === 'pair1') {
      if (!a.length) return null;
      Object.assign(ex, {
        title: 'First pair',
        task: frameTask + 'Join any corner with its edge into a normal pair: ' + I.UNIT_SLOTS.map((s) => unitText(s).replace(/<[^>]+>/g, '')).join(', ') +
          '. You may lift the ' + fw.column + ' with the ' + fw.acc + ' on the way, but at the end the ' + fw.nom + ' must be back in place.',
        start: base, scramble: rest(0),
        isDone: (st) => f2lDone(st) && joinedNormal(st).length >= 1,
        status: pairsStatus('pair1'),
      });
      ex.hints.push({ title: 'What a normal pair is', html: PAIR_WHAT + normalWhat() });
      ex.hints.push({ title: 'Which pair', html: '<p>The sample solution joins:</p><ul><li>' + where(sA.pair.c, base) + '</li><li>' + where(sA.pair.e, base) + '</li></ul><p>Any normal pair counts, though.</p>', highlight: [sA.pair.c, sA.pair.e] });
      ex.hints.push({ title: 'How to join them', html: PAIR_HOW + lastJoin(base, a, sA.pair) + backNote.replace('The normal pairs then sit', 'A normal pair then sits'), highlight: [sA.pair.c, sA.pair.e] });
      parts = [{ label: 'first pair', moves: a }];
      html = sA.html;
    } else if (level === 'pair2') {
      if (!b.length) return null;
      Object.assign(ex, {
        title: 'Second pair',
        task: 'One normal pair is already joined (' + pairName(sA.pair).replace(/<[^>]+>/g, '') + '). Using ' + fw.face + ' and U moves, join a second normal pair. At the end both must be joined and the ' + fw.nom + ' must be back in place.',
        start: afterA, scramble: rest(iA + 1),
        isDone: twoPairs,
        status: pairsStatus('pair2'),
      });
      ex.hints.push({ title: 'Which pair', html: '<p>The first pair is ' + pairName(sA.pair) + '.</p>' + second(afterA).replace('Second pair:', 'To go with it, the sample solution joins:') +
        '<p>Any other normal pair works just as well, though: ' + joinAnd(I.UNIT_SLOTS.filter((s) => s.c !== sA.pair.c).map(unitText)) + '.</p>', highlight: [sB.pair.c, sB.pair.e] });
      ex.hints.push({ title: 'How to join them', html: PAIR_HOW + KEEP + keepNote + lastJoin(afterA, b, sB.pair) + backNote, highlight: [sA.pair.c, sA.pair.e, sB.pair.c, sB.pair.e] });
      parts = [{ label: 'second pair', moves: b }];
      html = sB.html;
    } else {
      if (!a.length || !c.length) return null;
      Object.assign(ex, {
        title: 'Five edges and two corners',
        task: frameTask + 'Join two normal corner–edge pairs, then place the pairs and the remaining edges. Only three corners may be left over for a commutator.',
        start: base, scramble: rest(0),
        isDone: placed,
        status: pairsStatus('all3'),
      });
      ex.hints.push({ title: 'The approach', html: '<p>The step has three parts: join the first normal pair, join the second one, then place both pairs together with the remaining three edges. The corners aren\'t solved separately – two ride along with the pairs and three are left over for a commutator.</p>' + PAIR_WHAT + normalWhat() });
      ex.hints.push({ title: 'First pair', html: first + PAIR_HOW + '<p>Put the ' + fw.acc + ' back in place before you go on.</p><p>Moves: ' + alg(a) + '</p>', highlight: [sA.pair.c, sA.pair.e] });
      ex.hints.push({ title: 'Second pair', html: second(afterA).replace('Second pair:', 'After the first pair as in the sample:') + KEEP + backNote + '<p>Moves: ' + (b.length ? alg(b) : 'none – the pair is already joined') + '</p>', highlight: [sB.pair.c, sB.pair.e] });
      ex.hints.push({ title: 'Placing', html: unitsWhat() + '<p>After both pairs as in the sample:</p>' + unitList(afterB) + (sC.cycles ? cycleHow() : '') + '<p>Sample placing:</p>' + stageList(sC.parts, false), highlight: units });
      parts = [{ label: 'first pair', moves: a }, { label: 'second pair', moves: b }].concat(sC.parts);
      html = '<ul><li>first pair: ' + alg(a) + '</li><li>second pair: ' + (b.length ? alg(b) : 'already joined') + '</li></ul><p>Placing:</p>' + stageList(sC.parts, true) + mergedNote(parts);
    }
    if (ex.isDone(ex.start)) return null;
    return finish(ex, parts.filter((p) => p.moves.length), html);
  }

  // ---------- shared ----------
  // Adds the sample solution (tagged part by part), its notation and the last hint.
  function finish(ex, parts, html) {
    const raw = [];
    ex.tagLabels = {};
    parts.forEach((p, i) => {
      ex.tagLabels['p' + i] = p.label;
      for (const m of p.moves) raw.push({ m, tag: parts.length > 1 ? 'p' + i : undefined });
    });
    ex.moves = I.cancelTagged(raw);
    ex.sample = C.algToString(ex.moves.map((x) => x.m));
    ex.marks = [];
    ex.bad = [];
    ex.hints.push({ title: 'Full solution', action: 'solution', html: '<p>The sample solution takes <b>' + movesWord(ex.moves.length) + '</b>.</p>' + (html || '') });
    return ex;
  }

  const guides = () => ({
    squares:
      '<p>The Heise method starts with four <b>squares</b> around the bottom, yellow face. Together they make up the first two layers minus the front-right column.</p>' +
      '<ul><li>An <b>outer square</b> is a 1×2×2 block: the center of a side face, the bottom edge below it, the side edge next to it and the corner between them.</li>' +
      '<li>An <b>inner square</b> is just a bottom edge attached to its center.</li></ul>' +
      (S.match()
        ? '<p>A square holds together at its center, so a turn of its face moves it as a whole. Here every square goes <b>straight into its final place</b>, so the colors match from the start: ' +
          'the first square and the inner one make a solved 2×2×2 block, the third square extends it to 2×2×3 and the fourth completes the first two layers minus the column. ' +
          '(Heise himself only parks the squares in a best-fit position and aligns them in step 2; switch off “Match colors between squares” to practice it that way.)</p>'
        : '<p>A square holds together at its center, so a turn of its face moves it as a whole. It doesn\'t have to be in its final place: a finished square is parked in a <b>best-fit position</b>, ' +
          'snugly against what\'s already built. The first square and the inner one make a 2×2×2 block, the third square extends it to 2×2×3 and the fourth fills in the rest. ' +
          'Only the shape matters – the colors between the squares don\'t have to match until step 2, where each face turns its square into place.</p>') +
      '<ol><li><b>Pick a square.</b> Look for pieces that already hold together, or that a single move would join. Each of the four bottom corners can form a square at either of the two side faces it belongs to. Three corners get a square; the fourth one is left for the free column. ' +
      'The sample solutions always leave the front-right corner, so that the rest of the solve can be described with fixed faces – your own squares count with any corner left over.</li>' +
      '<li><b>The second one is the inner square.</b> After the first square, bring the bottom edge its corner still misses to its center; the two can then make a 2×2×2 block. ' +
      (S.match() ? '' : 'When the first square sits next to the free column, the bottom edge across that column works too: turned with its face, the square fits against it just as well, only the colors between the two stay off until step 2. ') +
      'It\'s the easiest square, but only while there\'s room on the cube: built second it costs about 2 moves on average, built last over 4, because it has to squeeze through between three finished squares. Heise recommends this order too; it isn\'t mandatory.</li>' +
      '<li><b>Align, then join.</b> A corner and an edge can go together in six ways and only one of them is right: they must touch with both of the colors they share. ' +
      'So don\'t look for the join right away, but for the position one move earlier: one piece in the layer you\'re about to turn, the other just outside it, placed so that after the turn they meet with matching colors. Then a single move joins them.</li>' +
      '<li><b>An outer square in three stages.</b> First the corner + edge pair, then the second edge to the center, and finally join the pair with the center and that edge. ' +
      'The pair with the corner is harder, so it usually comes first – while there\'s still room on the cube. But when the edge is already at the center, or a single move gets it there, start with that. The sample solutions follow exactly these stages.</li>' +
      (S.match()
        ? '<li><b>Then drop it into place.</b> A finished square may still sit turned at its center; one turn of its face brings it home. '
        : '<li><b>Then fit it.</b> Turn the faces until the new square sits against the block. A 2×2×2 block and a 2×2×3 block each have just two best-fit positions: ' +
          'usually the solved one, and one more where the block sits a quarter turn away and the colors between the squares are off. Take whichever is closer. ') +
      'Often the joining move can be chosen so that the square lands there right away.</li>' +
      '<li><b>Grow one block.</b> The third square is a neighbor of the 2×2×2 block, so that the two make a 2×2×3 block; the fourth one is whatever is left.</li>' +
      '<li><b>Don\'t tear apart what holds.</b> Move joined pieces only with a layer that contains all of them. The center doesn\'t move, so whatever already holds at a center should only be turned with that center\'s face.</li>' +
      '<li><b>When a finished block is in the way.</b> Either move it aside first, make the move and bring the block back. Or make the move, remember it, sort out what you need to, and bring the block back with the opposite move. ' +
      'With the fourth square you often can\'t avoid breaking something temporarily.</li>' +
      '<li><b>Watch the layout.</b> In the end every side face has exactly one square: three outer ones and one inner one' + (S.match() ? '. ' : ', and a few face turns must be enough to align them. ') +
      'A quick check: there\'s no white sticker in any finished square.</li></ol>' +
      '<p>Because of the stages, the sample solutions are about 2 moves longer on average than the shortest possible build, but you can follow them and repeat them.</p>',
    orient: S.match()
      ? '<p>The squares are already in their final places, so this step only gets rid of the incorrect edges.</p>' + EO_RULE + EO_HOW
      : '<p>The step has two parts. First the squares get turned into place, then you get rid of the incorrect edges.</p>' +
        '<p><b>Aligning the squares</b></p>' + ALIGN_HOW +
        '<p><b>Edge orientation</b></p>' + EO_RULE + EO_HOW +
        '<p>More experienced solvers do the aligning and the orientation at once, because turning a square also changes which edges are incorrect. The “Whole step” task shows, next to its sample solution, how many moves that would take.</p>',
    pairs:
      '<p>Five edges and five corners remain. No edge is incorrect, so the pairs can be built with just the top face and one side face. The edge in the column shows which one: ' +
      'if it has white at the front, it\'s <span class="alg">R</span> and <span class="alg">U</span> moves; if it has white on the right, <span class="alg">F</span> and <span class="alg">U</span> moves. ' +
      'The two situations are mirror images of each other and practice alternates between them; the one with R and U is described below.</p>' +
      '<p>The corners aren\'t solved separately: two stick to their edges and ride along with them, three are left over for a commutator. Heise calls this the “two pairs” approach.</p>' +
      '<p><b>1. Normal pairs</b></p>' + PAIR_WHAT + normalWhat() +
      '<p><b>2. First and second pair</b></p>' + PAIR_HOW + KEEP + '<p>After each pair, put the right layer back in place: the squares may come apart while a pair is being built, but not for longer. The normal pairs then sit either in the column or in the top layer.</p>' +
      '<p><b>3. Units</b></p>' + unitsWhat() +
      '<p><b>4. Placing</b></p>' + PLACE_PLAN +
      '<p><b>5. Pair 3-cycle</b></p>' + cycleHow() +
      '<p>You\'re done when all the edges are in place and at most three corners are left over for a commutator.</p>' +
      '<p><b>What else Heise has.</b> He treats the pair 3-cycle as the default tool, not always the shortest one. He also describes other routes that aren\'t practiced here:</p>' +
      '<ul><li><b>Inverted pairs.</b> During <span class="alg">R … R\'</span> moves, one inverted pair can be hidden at the bottom back right, so you can work with it using R and U moves alone (“R conjugation”). Two inverted pairs are the hardest case.</li>' +
      '<li><b>Swapping through the column.</b> <span class="alg">R U R\'</span> as in the simple swap, when it happens not to break any pair; otherwise the pair is moved out of the way first and brought back afterwards.</li>' +
      '<li><b>F2 conjugation and “down-under”</b> (<span class="alg">B2 D\'</span>): they briefly borrow another part of the cube to turn a complicated case into an easy one.</li>' +
      '<li><b>Shuffle.</b> A few R and U moves by trial and error, when none of the above can be used.</li></ul>' +
      '<p>The sample solutions choose the pairs so that placing almost always takes at most one pair 3-cycle.</p>',
  });

  const BUILD = {
    sq1: () => buildSquare(0),
    sq2: () => buildSquare(1),
    sq3: () => buildSquare(2),
    sq4: () => buildSquare(3),
    sqAll: buildSquaresAll,
    align: buildAlign,
    swap: () => buildOrient('swap'),
    criss: () => buildOrient('criss'),
    eo: () => buildOrient(null),
    both: buildStep2,
    pair1: () => buildPairs('pair1'),
    pair2: () => buildPairs('pair2'),
    place1: () => buildPairs('place1'),
    place2: () => buildPairs('place2'),
    all3: () => buildPairs('all3'),
  };
  // A new task for the given level. Unsuitable ones (already done, no moves) are thrown away and drawn again.
  function make(levelId) {
    S.init();
    const build = BUILD[levelId];
    if (!build) throw new Error('Unknown practice level: ' + levelId);
    for (let i = 0; i < 400; i++) {
      const ex = build();
      if (ex && !ex.isDone(ex.start) && ex.isDone(apply(ex.start, ex.moves.map((x) => x.m)))) {
        ex.level = levelId;
        return ex;
      }
    }
    throw new Error('Practice: could not prepare a task for ' + levelId);
  }

  // GUIDES depend on how the squares are built (S.setMatch), so they are put together when asked for
  const StepDrill = { TOPICS, get GUIDES() { return guides(); }, make, _internal: { VIEWS, fitAny, randomLoose, hasFit, squaresStatus, eoStatus, shapeOf, fixedOk, joined, joinedNormal, twoPairs, placed } };
  if (isNode) module.exports = StepDrill;
  else root.StepDrill = StepDrill;
})(typeof window !== 'undefined' ? window : globalThis);
