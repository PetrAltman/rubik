/*
 * Rubik's cube solver using the Heise method – for every step it returns the moves and a written explanation.
 *
 *  Step 1: four squares (3 outer + 1 inner, the inner one second) sharing the yellow color;
 *          outer squares are built in stages the way a person does: corner + edge pair, second edge to the center, joining;
 *          every finished square is parked in a best-fit position: the squares sit together as a block (2×2×2, 2×2×3),
 *          though their colors need not match yet
 *  Step 2: aligning the squares (→ F2L minus one column) and orienting the remaining edges (Heise: no "incorrect" edge)
 *  Step 3: the remaining 5 edges and 2 corners: two normal pairs with R, U moves (or mirrored F, U – depending on the edges)
 *          and placing them with top-face turns and pair 3-cycles
 *  Step 4: the last 3 corners with a commutator (three twisted corners with two)
 */
(function (root) {
  'use strict';
  const C = typeof module !== 'undefined' && module.exports ? require('./cube.js') : root.Cube;
  const { T, N, INDEX: P, POS, GOOD, TWIST, FACE_ROT, FACES, NAMES, HOME, NORMALS } = C;

  const ALL = Array.from({ length: 18 }, (_, i) => i);
  const movesOfFaces = (faces) => ALL.filter((m) => faces.includes(FACES[C.faceOf(m)]));

  // =====================================================================================
  // General tools: pruning tables and IDA*
  // =====================================================================================
  function keyOf(st, pieces) {
    let k = 0;
    for (let i = pieces.length - 1; i >= 0; i--) k = k * 24 + st[pieces[i]];
    return k;
  }

  // BFS distance to the nearest goal in the state space of the chosen pieces (24^k states).
  function genTable(pieces, goalSubs, moves) {
    const k = pieces.length;
    const dist = new Uint8Array(Math.pow(24, k)).fill(255);
    let frontier = [];
    for (const g of goalSubs) {
      let key = 0;
      for (let i = k - 1; i >= 0; i--) key = key * 24 + g[i];
      if (dist[key] === 255) {
        dist[key] = 0;
        frontier.push(key);
      }
    }
    const sub = new Array(k);
    let d = 0;
    while (frontier.length) {
      const next = [];
      for (const idx of frontier) {
        let x = idx;
        for (let i = 0; i < k; i++) {
          sub[i] = x % 24;
          x = (x / 24) | 0;
        }
        for (const m of moves) {
          let nk = 0;
          for (let i = k - 1; i >= 0; i--) nk = nk * 24 + T[(m * N + pieces[i]) * 24 + sub[i]];
          if (dist[nk] === 255) {
            dist[nk] = d + 1;
            next.push(nk);
          }
        }
      }
      frontier = next;
      d++;
    }
    return dist;
  }

  // The same for larger groups of pieces – reachable states only, stored in a Map.
  function genMap(pieces, goalSubs, moves) {
    const k = pieces.length;
    const map = new Map();
    let frontier = [];
    const subKey = (sub) => {
      let key = 0;
      for (let i = k - 1; i >= 0; i--) key = key * 24 + sub[i];
      return key;
    };
    for (const g of goalSubs) {
      const key = subKey(g);
      if (!map.has(key)) {
        map.set(key, 0);
        frontier.push(Uint8Array.from(g));
      }
    }
    let d = 0;
    while (frontier.length) {
      const next = [];
      for (const sub of frontier) {
        for (const m of moves) {
          const ns = new Uint8Array(k);
          for (let i = 0; i < k; i++) ns[i] = T[(m * N + pieces[i]) * 24 + sub[i]];
          const key = subKey(ns);
          if (!map.has(key)) {
            map.set(key, d + 1);
            next.push(ns);
          }
        }
      }
      frontier = next;
      d++;
    }
    return map;
  }

  const stats = { nodes: 0 };

  // IDA*: the shortest sequence of the given moves after which isGoal holds. h must be an admissible heuristic.
  function ida(start, moves, h, isGoal, maxDepth) {
    const stack = [];
    for (let i = 0; i <= maxDepth + 1; i++) stack.push(new Uint8Array(N));
    stack[0].set(start);
    const path = [];
    function dfs(depth, bound, lastFace) {
      const st = stack[depth];
      const hv = h(st);
      if (depth + hv > bound) return false;
      stats.nodes++;
      if (hv === 0 && isGoal(st)) return true;
      if (depth === bound) return false;
      const nx = stack[depth + 1];
      for (let i = 0; i < moves.length; i++) {
        const m = moves[i];
        const f = (m / 3) | 0;
        if (f === lastFace || f === lastFace - 3) continue;
        const base = m * N;
        for (let p = 0; p < N; p++) nx[p] = T[(base + p) * 24 + st[p]];
        path.push(m);
        if (dfs(depth + 1, bound, f)) return true;
        path.pop();
      }
      return false;
    }
    for (let bound = h(start); bound <= maxDepth; bound++) {
      if (dfs(0, bound, -9)) return path.slice();
    }
    return null;
  }

  // Merges/cancels adjacent moves of the same face; every resulting move carries the tags of the parts it came from.
  function cancelTagged(list) {
    const out = [];
    for (const it of list) {
      let cur = { m: it.m, tags: it.tag ? [it.tag] : [] };
      while (cur && out.length && C.faceOf(out[out.length - 1].m) === C.faceOf(cur.m)) {
        const prev = out.pop();
        const pw = ((prev.m % 3) + 1 + (cur.m % 3) + 1) % 4;
        cur = pw === 0 ? null : { m: C.faceOf(prev.m) * 3 + pw - 1, tags: prev.tags.concat(cur.tags) };
      }
      if (cur) out.push(cur);
    }
    return out.map((x) => ({ m: x.m, tag: Array.from(new Set(x.tags)).join('+') || undefined }));
  }

  // =====================================================================================
  // Mirroring
  // =====================================================================================
  // Step 3 only knows the moves R, U. When the edges after step 2 fit the moves F, U instead, the mirror image of the cube
  // is solved (plane between the front and right faces: F<->R, L<->B, turn directions flip) and the moves, pieces and texts
  // are converted back.
  const MIR_FACE = { U: 'U', D: 'D', F: 'R', R: 'F', L: 'B', B: 'L' };
  const CANON = {};
  NAMES.forEach((n) => {
    CANON[n.split('').sort().join('')] = n;
  });
  const mirrorName = (name) => (name.length === 1 ? MIR_FACE[name] : CANON[name.split('').map((l) => MIR_FACE[l]).sort().join('')]);
  const MIR_PIECE = NAMES.map((n) => P[mirrorName(n)]);
  const mirrorMove = (m) => FACES.indexOf(MIR_FACE[FACES[C.faceOf(m)]]) * 3 + (2 - (m % 3));
  const faceOfVec = (v) => NORMALS.findIndex((n) => n[0] === v[0] && n[1] === v[1] && n[2] === v[2]);
  // which face the sticker with home face f points to on a piece in state s
  const facing = (s, f) => faceOfVec(C.mvec(C.ROT[s], NORMALS[f]));
  const MIR_ROT = (() => {
    const mf = FACES.map((l) => FACES.indexOf(MIR_FACE[l]));
    const out = [];
    for (let s = 0; s < 24; s++) {
      let found = -1;
      for (let s2 = 0; s2 < 24 && found < 0; s2++) {
        let ok = true;
        for (let f = 0; f < 6 && ok; f++) ok = facing(s2, f) === mf[facing(s, mf[f])];
        if (ok) found = s2;
      }
      out.push(found);
    }
    return out;
  })();
  function mirrorState(st) {
    const out = new Uint8Array(N);
    for (let p = 0; p < N; p++) out[MIR_PIECE[p]] = MIR_ROT[st[p]];
    return out;
  }
  // The texts are being written about the mirror image: names of pieces, positions, faces and moves in them are converted back.
  let mirText = false;
  function flipText(on, fn) {
    const prev = mirText;
    mirText = prev !== !!on;
    try {
      return fn();
    } finally {
      mirText = prev;
    }
  }
  const mName = (name) => (mirText ? mirrorName(name) : name);
  const mvName = (m) => C.moveName(mirText ? mirrorMove(m) : m);
  // words for the face that step 3 turns besides the top one (no articles)
  const frameWords = () => (mirText
    ? { face: 'F', nom: 'front layer', acc: 'front layer', ins: 'front', column: 'front-left column', where: 'at the front left' }
    : { face: 'R', nom: 'right layer', acc: 'right layer', ins: 'right', column: 'back-right column', where: 'at the back right' });

  // =====================================================================================
  // Texts
  // =====================================================================================
  // The fields are grammatical forms the texts were first written with; in English they are all the same word.
  const colorWord = (w) => ({ pre: w, m: w, f: w, gen: w, acc: w });
  const COL = {
    U: colorWord('white'),
    D: colorWord('yellow'),
    F: colorWord('green'),
    B: colorWord('blue'),
    R: colorWord('red'),
    L: colorWord('orange'),
  };
  const FACE_WORD = { U: 'top', D: 'bottom', F: 'front', B: 'back', R: 'right', L: 'left' };
  function colors(name, gender) {
    const ls = name.split('');
    return ls.map((l, i) => (i < ls.length - 1 ? COL[l].pre : COL[l][gender])).join('-');
  }
  const bold = (name) => '<b class="pc">' + name + '</b>';
  const pos = (name) => bold(mName(name));
  const nm = (i) => mName(NAMES[i]);
  function pc(i) {
    const name = nm(i);
    return (i < 8 ? 'corner ' : 'edge ') + bold(name) + ' (' + colors(name, 'm') + ')';
  }
  const alg = (moves) => '<span class="alg">' + (moves.length ? C.algToString(mirText ? moves.map(mirrorMove) : moves) : '–') + '</span>';
  const slotName = (p, st) => NAMES[POS[p * 24 + st[p]]];
  function joinAnd(items) {
    if (items.length <= 1) return items.join('');
    return items.slice(0, -1).join(', ') + ' and ' + items[items.length - 1];
  }
  function movesWord(n) {
    return n === 1 ? '1 move' : n + ' moves';
  }

  // =====================================================================================
  // Step definitions
  // =====================================================================================
  // F2L without the FR column: 3 corners + 7 edges
  const F2L = ['DFL', 'DBL', 'DBR', 'DF', 'DL', 'DB', 'DR', 'FL', 'BL', 'BR'].map((n) => P[n]);
  const LOOSE_EDGES = ['UF', 'UL', 'UB', 'UR', 'FR'].map((n) => P[n]);
  const LOOSE_CORNERS = ['UFR', 'UFL', 'UBL', 'UBR', 'DFR'].map((n) => P[n]);

  // Corner–edge pairs among the loose pieces (a corner and an edge that are neighbours on the solved cube)
  const PAIRS = [];
  for (const c of LOOSE_CORNERS) {
    for (const e of LOOSE_EDGES) {
      if (NAMES[e].split('').every((l) => NAMES[c].includes(l))) PAIRS.push({ c, e });
    }
  }

  const SQUARES = [
    { face: 'F', names: ['DFL', 'DF', 'FL'], outer: true },
    { face: 'L', names: ['DFL', 'DL', 'FL'], outer: true },
    { face: 'L', names: ['DBL', 'DL', 'BL'], outer: true },
    { face: 'B', names: ['DBL', 'DB', 'BL'], outer: true },
    { face: 'B', names: ['DBR', 'DB', 'BR'], outer: true },
    { face: 'R', names: ['DBR', 'DR', 'BR'], outer: true },
    { face: 'F', names: ['DF'], outer: false },
    { face: 'L', names: ['DL'], outer: false },
    { face: 'B', names: ['DB'], outer: false },
    { face: 'R', names: ['DR'], outer: false },
  ];
  SQUARES.forEach((q, i) => {
    q.id = i;
    q.pieces = q.names.map((n) => P[n]);
    q.f = FACES.indexOf(q.face);
    q.rots = [0].concat(FACE_ROT[q.f]); // state of the square's pieces when it is turned by k quarter turns of its face
  });
  // The four possible splits of F2L−1 into squares (every side face has exactly one).
  const DECOMPS = [
    [0, 2, 4, 9],
    [0, 2, 5, 8],
    [0, 3, 5, 7],
    [1, 3, 5, 6],
  ];

  let tables = null;
  function init() {
    if (tables) return tables;
    const t = {};
    // distance of a square to its final place
    t.sqHome = SQUARES.map((q) => genTable(q.pieces, [q.pieces.map(() => 0)], ALL));
    // edge orientation: moves U, R, F; helper tables for the F2L−1 pieces that these moves disturb
    const URF = movesOfFaces('URF');
    t.eoEdgesPieces = ['DF', 'FL', 'DR', 'BR'].map((n) => P[n]);
    t.eoCornersPieces = ['DFL', 'DBR'].map((n) => P[n]);
    t.eoEdges = genTable(t.eoEdgesPieces, [[0, 0, 0, 0]], URF);
    t.eoCorners = genTable(t.eoCornersPieces, [[0, 0]], URF);
    // step 3: pairs are built with R, U moves only
    const RU = movesOfFaces('RU');
    // distance of a pair to "joined" (corner and edge have the same rotation = they stick together with matching colors)
    const same = [];
    for (let r = 0; r < 24; r++) same.push([r, r]);
    t.pairTab = PAIRS.map((p) => genTable([p.c, p.e], same, RU));
    // commutators
    buildCatalogs(t);
    tables = t;
    return t;
  }

  // By how many quarter turns of its face the square is rotated (0..3), or −1 when it does not hold together.
  function squareTurn(q, st) {
    const s = st[q.pieces[0]];
    for (let i = 1; i < q.pieces.length; i++) if (st[q.pieces[i]] !== s) return -1;
    return q.rots.indexOf(s);
  }
  // Which squares may come next. They are chosen so that the solved part grows as one block: outer, then the inner
  // one that completes a 2×2×2 block with it, then the outer one that extends the block to 2×2×3, then the last one.
  // How the squares are built unless a call says otherwise (see "Best fit" below):
  // false = finished squares are parked in a best-fit position (Heise), true = the colors between them match right away.
  let matchMode = false;
  const setMatch = (v) => {
    matchMode = !!v;
  };
  function nextSquares(built, match = matchMode) {
    const stage = built.length;
    return SQUARES.filter(
      (q) => q.outer === (stage !== 1) && !built.includes(q.id) &&
        DECOMPS.some((d) => d.includes(q.id) && built.every((b) => d.includes(b))) &&
        fitTargets(built.concat(q.id), match).length > 0
    );
  }

  // =====================================================================================
  // Best fit (Heise): finished squares are parked so that they sit together as a block
  // =====================================================================================
  // The squares only have to form the block's shape – every square holds at its own center, but the colors between
  // the squares need not match. A 2×2×2 block (outer + inner square) and a 2×2×3 block (three squares) each have just
  // two such positions; when the squares are neighbors in the solved cube, one of them is the solved one. All four
  // squares may be left with a few of them turned. Step 2 starts by turning everything home; "debt" is how many
  // moves that will take.
  // The other way to build (option "match"): only positions without debt count, so the colors match from the start,
  // every block is built right in its final place and nothing is left to align.
  const SIDE_MOVES = movesOfFaces('FLBR');
  const CORNER_EDGES = NAMES.map((n, c) => (c < 8 ? NAMES.map((e, i) => (i >= 8 && e.split('').every((l) => n.includes(l)) ? i : -1)).filter((i) => i >= 0) : null));
  const piecesOf = (ids) => [].concat(...ids.map((id) => SQUARES[id].pieces));
  function blockShaped(ids, st) {
    const occ = new Set();
    const pieces = piecesOf(ids);
    for (const p of pieces) occ.add(POS[p * 24 + st[p]]);
    if (occ.size !== pieces.length) return false;
    for (const id of ids) {
      const q = SQUARES[id];
      if (q.outer && !CORNER_EDGES[POS[q.pieces[0] * 24 + st[q.pieces[0]]]].every((e) => occ.has(e))) return false;
    }
    return true;
  }
  // The shortest way to turn the given squares home with side-face moves only.
  function alignMoves(st, ids, maxDepth) {
    const t = init();
    const tabs = ids.map((id) => ({ tab: t.sqHome[id], pieces: SQUARES[id].pieces }));
    const pieces = piecesOf(ids);
    const h = (x) => {
      let best = 0;
      for (let i = 0; i < tabs.length; i++) {
        const v = tabs[i].tab[keyOf(x, tabs[i].pieces)];
        if (v > best) best = v;
      }
      return best;
    };
    const home = (x) => {
      for (let i = 0; i < pieces.length; i++) if (x[pieces[i]] !== 0) return false;
      return true;
    };
    return ida(st, SIDE_MOVES, h, home, maxDepth);
  }
  // The best-fit positions of the given squares (ordered as they are built): { ks: turn of each square, debt }, cheapest first.
  const fitCache = new Map();
  function fitTargets(ids, match = matchMode) {
    const key = ids.join(',') + (match ? 'm' : '');
    if (fitCache.has(key)) return fitCache.get(key);
    if (match) {
      const exact = fitTargets(ids, false).filter((x) => x.debt === 0);
      fitCache.set(key, exact);
      return exact;
    }
    const out = [];
    for (let x = 0; x < Math.pow(4, ids.length); x++) {
      const ks = ids.map((_, i) => (x >> (2 * i)) & 3);
      const st = C.solved();
      ids.forEach((id, i) => {
        for (const p of SQUARES[id].pieces) st[p] = SQUARES[id].rots[ks[i]];
      });
      if (ids.length > 1 && !blockShaped(ids, st)) continue;
      // all four squares: only positions that a few turns align
      const sol = alignMoves(st, ids, ids.length === 4 ? 3 : 6);
      if (sol) out.push({ ks, debt: sol.length });
    }
    out.sort((a, b) => a.debt - b.debt);
    fitCache.set(key, out);
    return out;
  }
  // Every admissible order of squares, cut to n squares (one order per set of squares).
  const fitChainsOf = [null, null];
  function chainsOf(n, match = matchMode) {
    let fitChains = fitChainsOf[match ? 1 : 0];
    if (!fitChains) {
      fitChains = fitChainsOf[match ? 1 : 0] = [[], [], [], [], []];
      const seen = new Set();
      (function rec(built) {
        if (built.length) {
          const key = built.slice().sort((a, b) => a - b).join(',');
          if (!seen.has(key)) {
            seen.add(key);
            fitChains[built.length].push(built);
          }
        }
        if (built.length < 4) for (const q of nextSquares(built, match)) rec(built.concat(q.id));
      })([]);
    }
    return fitChains[n];
  }
  // Which best-fit position the given squares are in right now, or null.
  function fitOf(ids, st, match = matchMode) {
    const ks = ids.map((id) => squareTurn(SQUARES[id], st));
    if (ks.some((k) => k < 0)) return null;
    const hit = fitTargets(ids, match).find((x) => x.ks.every((k, i) => k === ks[i]));
    return hit ? { ids, ks, debt: hit.debt } : null;
  }
  // Do some n squares already sit in a best-fit position? (n = 1: an outer square holds together at its center)
  function fitsNow(st, n, match = matchMode) {
    for (const ids of chainsOf(n, match)) {
      const f = fitOf(ids, st, match);
      if (f) return f;
    }
    return null;
  }

  // =====================================================================================
  // Building a square in stages (Heise): corner + edge pair, second edge to the center, joining the two
  // =====================================================================================
  // Every stage has a clear goal and is the shortest on its own; after each of them the squares built earlier are back
  // where they were. The last stage ends in the nearest best-fit position (on a tie the one that is easier to align later).
  // The whole is on average about 2 moves longer than the shortest "all at once" build, but it can be followed and repeated.
  // pairEdge: which edge (1 = bottom, 2 = side) is paired with the corner; first: what to start with.
  const SQUARE_PLANS = [
    { pairEdge: 1, first: 'pair' },
    { pairEdge: 2, first: 'pair' },
    { pairEdge: 1, first: 'centre' },
    { pairEdge: 2, first: 'centre' },
  ];
  const SAME_ROT = Array.from({ length: 24 }, (_, r) => [r, r]);
  function squarePlan(t, from, q, built, plan, best, match) {
    const all = built.concat(q.id);
    const builtPieces = piecesOf(built);
    const okBuilt = (s) => {
      for (let i = 0; i < builtPieces.length; i++) if (s[builtPieces[i]] !== from[builtPieces[i]]) return false;
      return true;
    };
    const tabs = t.sqParts || (t.sqParts = { pair: new Map(), centre: new Map(), at: new Map(), any: new Map() });
    // distance of a square to "holds together at its center" (in any rotation)
    const anyTab = (id) => {
      if (!tabs.any.has(id)) tabs.any.set(id, genTable(SQUARES[id].pieces, SQUARES[id].rots.map((r) => SQUARES[id].pieces.map(() => r)), ALL));
      return tabs.any.get(id);
    };
    // distance of a square to "at its center, turned by k"
    const atTab = (id, k) => {
      const key = id * 4 + k;
      if (!tabs.at.has(key)) tabs.at.set(key, genTable(SQUARES[id].pieces, [SQUARES[id].pieces.map(() => SQUARES[id].rots[k])], ALL));
      return tabs.at.get(key);
    };
    const prefix = [];
    let st = Uint8Array.from(from);
    const add = (kind, pieces, h, goal) => {
      const sol = ida(st, ALL, h, goal, 14);
      if (!sol) return false;
      prefix.push({ kind, pieces, moves: sol });
      st = C.applyAlg(Uint8Array.from(st), sol);
      return true;
    };
    if (q.outer) {
      const c = q.pieces[0];
      const e1 = q.pieces[plan.pairEdge];
      const e2 = q.pieces[3 - plan.pairEdge];
      const pk = c * 32 + e1;
      const ck = q.id * 32 + e2;
      if (!tabs.pair.has(pk)) tabs.pair.set(pk, genTable([c, e1], SAME_ROT, ALL));
      if (!tabs.centre.has(ck)) tabs.centre.set(ck, genTable([e2], q.rots.map((r) => [r]), ALL));
      const pT = tabs.pair.get(pk);
      const cT = tabs.centre.get(ck);
      const hP = (s) => pT[s[c] + 24 * s[e1]];
      const hC = (s) => cT[s[e2]];
      const hBoth = (s) => {
        const a = hP(s);
        const b = hC(s);
        return a > b ? a : b;
      };
      const pairFirst = plan.first === 'pair';
      const pairStage = () => add('pair', [c, e1], pairFirst ? hP : hBoth, okBuilt);
      const centreStage = () => add('centre', [e2], pairFirst ? hBoth : hC, okBuilt);
      if (!(pairFirst ? pairStage() && centreStage() : centreStage() && pairStage())) return best;
    }
    const prefixLen = plainLen(prefix);
    // The last stage finishes the square and parks everything in the nearest best-fit position.
    const targets = fitTargets(all, match);
    const packed = (ks) => ks.reduce((a, k, n) => a + (k << (2 * n)), 0);
    const debtOf = new Map(targets.map((x) => [packed(x.ks), x.debt]));
    const turnsOf = (s) => {
      let key = 0;
      for (let n = 0; n < all.length; n++) {
        const k = squareTurn(SQUARES[all[n]], s);
        if (k < 0) return -1;
        key += k << (2 * n);
      }
      return key;
    };
    const maxOf = (hs) => (s) => {
      let m = 0;
      for (let n = 0; n < hs.length; n++) {
        const v = hs[n].tab[keyOf(s, hs[n].pieces)];
        if (v > m) m = v;
      }
      return m;
    };
    // a later plan has to be shorter, or as short and easier to align (one move may still merge with the stages before)
    const cap = Math.min(14, best ? best.len - prefixLen + 1 : 14);
    if (cap < 0) return best;
    let sol = ida(st, ALL, maxOf(all.map((id) => ({ tab: anyTab(id), pieces: SQUARES[id].pieces }))), (s) => debtOf.has(turnsOf(s)), cap);
    if (!sol) return best;
    let debt = debtOf.get(turnsOf(C.applyAlg(Uint8Array.from(st), sol)));
    // is a position that is easier to align later just as close?
    for (const target of targets) {
      if (target.debt >= debt) break;
      const want = [];
      all.forEach((id, n) => {
        for (const p of SQUARES[id].pieces) want.push(p, SQUARES[id].rots[target.ks[n]]);
      });
      const goal = (s) => {
        for (let n = 0; n < want.length; n += 2) if (s[want[n]] !== want[n + 1]) return false;
        return true;
      };
      const alt = ida(st, ALL, maxOf(all.map((id, n) => ({ tab: atTab(id, target.ks[n]), pieces: SQUARES[id].pieces }))), goal, sol.length);
      if (alt) {
        sol = alt;
        debt = target.debt;
        break;
      }
    }
    // the tail during which all the squares only turn with their faces is shown as a stage of its own
    const holds = (s) => all.every((id) => squareTurn(SQUARES[id], s) >= 0);
    const s = C.applyAlg(Uint8Array.from(st), sol);
    let cut = sol.length;
    for (let n = sol.length - 1; n >= 0; n--) {
      C.applyAlg(s, [C.invertMove(sol[n])]);
      if (!holds(s)) break;
      cut = n;
    }
    const stages = prefix.concat([{ kind: q.outer ? 'join' : 'inner', pieces: q.pieces.slice(), moves: sol.slice(0, cut) }]);
    if (cut < sol.length) stages.push({ kind: 'fit', pieces: piecesOf(all), moves: sol.slice(cut) });
    const len = plainLen(stages);
    if (!best || len < best.len || (len === best.len && debt < best.debt)) best = { q, stages, len, debt };
    return best;
  }
  // For every building stage: a name, an instruction (without moves) and a note on what happens during it.
  function squareStageNotes(from, plan, built) {
    const q = plan.q;
    const center = 'the ' + COL[q.face].m + ' center';
    const held = []; // which parts of this square already hold (functions of the state)
    let st = Uint8Array.from(from);
    return plan.stages.map((sg) => {
      const states = [st];
      for (const m of sg.moves) states.push(C.applyAlg(Uint8Array.from(states[states.length - 1]), [m]));
      st = states[states.length - 1];
      const mid = states.slice(1, -1);
      let label;
      let verb; // "join" / "bring": the instruction uses it as is, the note adds "s"
      let what;
      let done;
      if (sg.kind === 'pair') {
        label = 'corner + edge pair';
        verb = 'join';
        what = pc(sg.pieces[0]) + ' and ' + pc(sg.pieces[1]) + ' into a pair';
        done = 'corner ' + pos(NAMES[sg.pieces[0]]) + ' and edge ' + pos(NAMES[sg.pieces[1]]) + ' already stick together';
      } else if (sg.kind === 'join') {
        label = 'joining';
        verb = 'join';
        what = 'the pair with the center and the second edge';
        done = 'the square already holds together';
      } else if (sg.kind === 'fit') {
        // all the squares hold together and only turn with their faces
        label = plan.match ? 'into place' : 'best fit';
        verb = 'turn';
        what = (sg.moves.every((m) => FACES[C.faceOf(m)] === q.face) ? (q.outer ? 'the square' : 'the inner square') : 'the squares') +
          (built.length && !plan.match ? ' so that ' + (built.length === 1 ? 'the two' : 'all of them') + ' sit together as a block' : ' into place');
        done = '';
      } else {
        label = 'edge to center';
        verb = 'bring';
        what = pc(sg.pieces[0]) + ' to ' + center;
        done = 'edge ' + pos(NAMES[sg.pieces[0]]) + ' is already at ' + center;
      }
      const todo = verb + ' ' + what;
      let note = done;
      if (sg.moves.length) {
        note = verb + 's ' + what;
        if (sg.kind === 'pair') {
          // "align, then join": which piece the last move brings over
          const last = sg.moves[sg.moves.length - 1];
          const prev = states[states.length - 2];
          const n = NORMALS[C.faceOf(last)];
          const inLayer = (x) => {
            const h = HOME[POS[x * 24 + prev[x]]];
            return h[0] * n[0] + h[1] * n[1] + h[2] * n[2] === 1;
          };
          const ci = inLayer(sg.pieces[0]);
          if (ci !== inLayer(sg.pieces[1])) note += '; the last move ' + alg([last]) + ' brings ' + (ci ? 'the corner to the edge' : 'the edge to the corner');
        }
        const extra = [];
        if (held.some((ok) => mid.some((s) => !ok(s)))) extra.push('the part of this square that already held comes apart for a moment and rejoins');
        const blockWord = built.length === 1 ? 'the first square' : 'the finished block';
        const blockOut = (s) => built.some((b) => SQUARES[b].pieces.some((p) => s[p] !== from[p]));
        const broken = mid.some((s) => built.some((b) => squareTurn(SQUARES[b], s) < 0));
        if (sg.kind !== 'fit') {
          if (broken) extra.push('a finished square comes apart for a moment and the following moves restore it');
          if (blockOut(st)) {
            extra.push(blockWord + (sg === plan.stages[plan.stages.length - 1]
              ? ' ends up in a different position than before'
              : ' gets turned along the way and the next stage ' + (plan.match ? 'turns everything into place' : 'fits everything together')));
          }
          else if (!broken && mid.some(blockOut)) extra.push(blockWord + ' moves out of place for a moment and comes back');
        }
        if (extra.length) note += ' (' + extra.join('; ') + ')';
      }
      if (sg.kind === 'pair') held.push((s) => s[sg.pieces[0]] === s[sg.pieces[1]]);
      if (sg.kind === 'centre') held.push((s) => q.rots.includes(s[sg.pieces[0]]));
      return Object.assign({}, sg, { label, plan: todo + (sg.moves.length ? '' : ' – already done'), note });
    });
  }

  // =====================================================================================
  // Edge orientation after Heise
  // =====================================================================================
  // An edge "fits" the moves R, U when it can be solved with them alone (table GOOD); for the moves F, U the same, mirrored.
  // correct (ok) = fits both, neutral = fits only one, incorrect (bad) = fits neither.
  // On the cube: an incorrect edge is a white edge in the top layer with white on the side; the edge in the free column is neutral.
  const ruGood = (e, st) => !!GOOD[e * 24 + st[e]];
  const fuGood = (e, st) => !!GOOD[MIR_PIECE[e] * 24 + MIR_ROT[st[e]]];
  const edgeClass = (e, st) => (ruGood(e, st) ? (fuGood(e, st) ? 'ok' : 'neutral') : fuGood(e, st) ? 'neutral' : 'bad');
  const incorrectEdges = (st) => LOOSE_EDGES.filter((e) => !ruGood(e, st) && !fuGood(e, st));
  // for which pairs of faces all five edges fit
  const frameOf = (st) => ({ ru: LOOSE_EDGES.every((e) => ruGood(e, st)), fu: LOOSE_EDGES.every((e) => fuGood(e, st)) });
  const f2lSolved = (st) => {
    for (let i = 0; i < F2L.length; i++) if (st[F2L[i]] !== 0) return false;
    return true;
  };
  // Heise's goal of step 2: the first two layers minus the column and no incorrect edge
  const eoGoal = (st) => {
    if (!f2lSolved(st)) return false;
    for (let i = 0; i < LOOSE_EDGES.length; i++) {
      const e = LOOSE_EDGES[i];
      if (!ruGood(e, st) && !fuGood(e, st)) return false;
    }
    return true;
  };
  const columnEdge = (st) => LOOSE_EDGES.find((e) => POS[e * 24 + st[e]] === P.FR);

  // The maneuvers the orientation is made of. Each leaves the first two layers minus the column in place.
  let eoMacros = null;
  function getEoMacros() {
    if (eoMacros) return eoMacros;
    const mk = (kind, group, text, extra) => Object.assign({ kind, group, moves: C.parseAlg(text) }, extra);
    eoMacros = [];
    for (const u of ['U', "U'", 'U2']) eoMacros.push(mk('turn', 'turn', u));
    for (const u of ['U', "U'", 'U2']) eoMacros.push(mk('swap', 'swapR', 'R ' + u + " R'", { face: 'R' }));
    for (const u of ['U', "U'", 'U2']) eoMacros.push(mk('swap', 'swapF', "F' " + u + ' F', { face: 'F' }));
    eoMacros.push(mk('criss', 'crissA', "F R' F' R", { inv: 'crissB' }));
    eoMacros.push(mk('criss', 'crissB', "R' F R F'", { inv: 'crissA' }));
    return eoMacros;
  }
  const plainLen = (parts) => cancelTagged([].concat(...parts.map((p) => p.moves.map((m) => ({ m }))))).length;

  // The shortest edge orientation with moves U, R, F and its split into named maneuvers (U turn, simple swap, criss/cross).
  // Adjacent moves of the same face merge where maneuvers meet, so the split is usually as long as the shortest solution.
  // maxLen: do not look for longer solutions (return null) – used when drawing easy tasks.
  function orientEdges(start, maxLen) {
    const t = init();
    const URF = movesOfFaces('URF');
    const h = (st) => {
      const a = t.eoEdges[keyOf(st, t.eoEdgesPieces)];
      const b = t.eoCorners[keyOf(st, t.eoCornersPieces)];
      return a > b ? a : b;
    };
    const opt = ida(start, URF, h, eoGoal, maxLen == null ? 14 : maxLen);
    if (!opt) {
      if (maxLen != null) return null;
      throw new Error('Step 2: edge orientation not found');
    }
    if (!opt.length) return { optimal: 0, parts: [] };
    const macros = getEoMacros();
    const limit = opt.length + 1; // a split into maneuvers that is one move longer beats an unreadable shortest solution
    let best = null;
    let bestScore = Infinity;
    const seq = [];
    (function rec(st, raw) {
      if (seq.length && eoGoal(st)) {
        const len = plainLen(seq);
        const score = len * 100 + seq.filter((x) => x.kind !== 'turn').length * 10 + seq.length;
        if (len <= limit && score < bestScore) {
          bestScore = score;
          best = seq.slice();
        }
        return;
      }
      if (seq.length >= 6) return;
      const last = seq[seq.length - 1];
      for (const mc of macros) {
        if (last && ((mc.kind !== 'criss' && last.group === mc.group) || last.inv === mc.group)) continue;
        const raw2 = raw + mc.moves.length;
        // at most one move merges at every joint
        if (raw2 - seq.length > limit || (raw2 - seq.length) * 100 >= bestScore) continue;
        seq.push(mc);
        rec(C.applyAlg(Uint8Array.from(st), mc.moves), raw2);
        seq.pop();
      }
    })(Uint8Array.from(start), 0);
    if (!best) return { optimal: opt.length, parts: [{ kind: 'other', moves: opt }] };
    return { optimal: opt.length, parts: best.map((mc) => ({ kind: mc.kind, face: mc.face, moves: mc.moves.slice() })) };
  }

  const CLASS_WORD = { ok: 'correct', neutral: 'neutral', bad: 'incorrect' };
  const edgeColors = (e) => colors(NAMES[e], 'f');
  // For every part of the orientation: a name and what it does to the edges.
  function eoPartNotes(start, parts) {
    let st = Uint8Array.from(start);
    return parts.map((p) => {
      const before = st;
      st = C.applyAlg(Uint8Array.from(st), p.moves);
      let label;
      let note;
      if (p.kind === 'turn') {
        label = 'U turn';
        note = 'turns the top layer so that the next maneuver catches the right edges';
      } else if (p.kind === 'swap') {
        const out = columnEdge(before);
        const inn = columnEdge(st);
        label = 'simple swap';
        note = 'simple swap with the ' + (p.face === 'R' ? 'right' : 'front') + ' face: the ' + edgeColors(out) + ' edge comes up out of the column and is now ' + CLASS_WORD[edgeClass(out, st)] +
          '; the ' + edgeColors(inn) + ' edge (was ' + CLASS_WORD[edgeClass(inn, before)] + ') drops into the column in its place and is now ' + CLASS_WORD[edgeClass(inn, st)];
      } else {
        const ch = LOOSE_EDGES.filter((e) => edgeClass(e, before) !== edgeClass(e, st));
        label = p.kind === 'criss' ? 'criss/cross' : 'edge orientation';
        note = (p.kind === 'criss' ? 'criss/cross: ' : '') + (ch.length
          ? joinAnd(ch.map((e) => 'the ' + edgeColors(e) + ' edge is now ' + CLASS_WORD[edgeClass(e, st)] + ' (was ' + CLASS_WORD[edgeClass(e, before)] + ')'))
          : 'the edges are only rearranged');
      }
      return Object.assign({}, p, { label, note });
    });
  }
  // Tagged moves of the whole orientation (tags p0, p1… by part; merged where parts meet).
  function eoTagged(parts) {
    const raw = [];
    const labels = {};
    parts.forEach((p, i) => {
      labels['p' + i] = p.label;
      for (const m of p.moves) raw.push({ m, tag: parts.length > 1 ? 'p' + i : undefined });
    });
    return { moves: cancelTagged(raw), labels };
  }
  // Which faces the solve continues with after the edge orientation.
  function frameNote(st) {
    const fr = frameOf(st);
    if (fr.ru && fr.fu) {
      return 'The green-red edge sits in the column and all white edges are on top with white facing up. Step 3 would work with either the right or the front face; I take the right one (moves <span class="alg">R</span> and <span class="alg">U</span>).';
    }
    return 'The edge in the column (' + edgeColors(columnEdge(st)) + ') has its white sticker ' + (fr.ru ? 'at the front' : 'on the right') + '. Step 3 therefore turns the ' + (fr.ru ? 'right' : 'front') +
      ' and top faces – moves <span class="alg">' + (fr.ru ? 'R' : 'F') + '</span> and <span class="alg">U</span>. The white sticker in the column always points to the side face that will not be turned.';
  }

  // The shortest joint solution of step 2 (aligning the squares and orienting at once, all six faces).
  let jointTabs = null;
  function shortestStep2(st) {
    if (!jointTabs) {
      const groups = [['DFL', 'DF', 'FL', 'DL'], ['DBL', 'DB', 'BL', 'DL'], ['DBR', 'DR', 'BR', 'DB']].map((g) => g.map((x) => P[x]));
      jointTabs = groups.map((g) => ({ g, tab: genTable(g, [g.map(() => 0)], ALL) }));
    }
    const h = (s) => {
      let m = 0;
      for (const x of jointTabs) {
        const d = x.tab[keyOf(s, x.g)];
        if (d > m) m = d;
      }
      return m;
    };
    return ida(st, ALL, h, eoGoal, 12);
  }

  // Corner analysis: which corners are not home and what kind of case remains.
  function cornerCase(st) {
    const bad = [];
    for (let p = 0; p < 8; p++) if (st[p] !== 0) bad.push(p);
    let type = 'other';
    if (bad.length === 0) type = 'solved';
    else if (bad.every((p) => POS[p * 24 + st[p]] === p)) type = bad.length === 2 ? 'twist2' : 'twistN';
    else if (bad.length === 3 && bad.every((p) => POS[p * 24 + st[p]] !== p)) type = 'cycle3';
    return { bad, type };
  }

  // =====================================================================================
  // Commutators
  // =====================================================================================
  function cornerKey(st) {
    let k = 0;
    for (let p = 7; p >= 0; p--) k = k * 24 + st[p];
    return k;
  }
  function buildCatalogs(t) {
    t.cat3 = new Map(); // key: the corner state that the commutator [P, Q] SOLVES
    t.catTwist = new Map();
    const add = (Pm, Qm) => {
      // the sequence Q P Q' P' creates the state e; its inverse P Q P' Q' therefore solves it
      const seq = Qm.concat(Pm, C.invertAlg(Qm), C.invertAlg(Pm));
      const e = C.stateOfAlg(seq);
      for (let p = 8; p < N; p++) if (e[p] !== 0) return;
      const cc = cornerCase(e);
      const cat = cc.type === 'cycle3' ? t.cat3 : cc.type === 'twist2' ? t.catTwist : null;
      if (!cat) return;
      const key = cornerKey(e);
      let list = cat.get(key);
      if (!list) cat.set(key, (list = []));
      if (list.length < 8) list.push({ P: Pm, Q: Qm });
    };
    for (let x = 0; x < 18; x++) {
      for (let y = 0; y < 18; y++) {
        if (C.faceOf(x) % 3 === C.faceOf(y) % 3) continue; // same or opposite face
        const ins = [x, y, C.invertMove(x)];
        for (let z = 0; z < 18; z++) {
          add(ins, [z]);
          add([z], ins);
        }
        if (x % 3 !== 1 && y % 3 !== 1) {
          const xi = C.invertMove(x);
          const yi = C.invertMove(y);
          const tw = [x, y, xi, yi, x, y, xi];
          for (let z = 0; z < 18; z++) {
            add(tw, [z]);
            add([z], tw);
          }
        }
      }
    }
  }

  // Finds S and a commutator [P, Q] such that S P Q P' Q' S' solves the given state (a 3-cycle or two twisted corners).
  function findCommutator(st, cat, opts) {
    // fewestSetup: for practice – first as few setup moves as possible, then prefer the insertion as part A, only then total length
    const simple = !!(opts && opts.fewestSetup);
    let best = null;
    let foundLen = -1;
    const seq = [];
    const consider = () => {
      const inv = C.invertAlg(seq);
      const u = C.stateOfAlg(inv);
      const v = C.applyAlg(C.compose(u, st), seq); // = S⁻¹ · state · S
      const list = cat.get(cornerKey(v));
      if (!list) return;
      if (foundLen < 0) foundLen = seq.length;
      for (const c of list) {
        const raw = [].concat(
          seq.map((m) => ({ m, tag: 'S' })),
          c.P.map((m) => ({ m, tag: 'A' })),
          c.Q.map((m) => ({ m, tag: 'B' })),
          C.invertAlg(c.P).map((m) => ({ m, tag: "A'" })),
          C.invertAlg(c.Q).map((m) => ({ m, tag: "B'" })),
          inv.map((m) => ({ m, tag: "S'" }))
        );
        const done = cancelTagged(raw);
        // on equal length prefer fewer setup moves and the "insertion" as part A
        const turnFirst = c.P.length === 1 ? 1 : 0;
        const score = (simple ? seq.length * 100000 + turnFirst * 10000 : seq.length * 10 + turnFirst) + done.length * 100;
        if (!best || score < best.score) best = { score, S: seq.slice(), P: c.P, Q: c.Q, raw, moves: done };
      }
    };
    const rec = (len, lastFace) => {
      if (seq.length === len) {
        consider();
        return;
      }
      for (let m = 0; m < 18; m++) {
        const f = (m / 3) | 0;
        if (f === lastFace || f === lastFace - 3) continue;
        seq.push(m);
        rec(len, f);
        seq.pop();
      }
    };
    for (let len = 0; len <= 5; len++) {
      if (foundLen >= 0 && len > foundLen + (simple ? 0 : 1)) break;
      rec(len, -9);
    }
    if (best) best.minSetup = foundLen;
    return best;
  }

  // Describes the insertion part: which single piece in the layer of the given face it changes.
  function insertionInfo(ins, face) {
    const e = C.stateOfAlg(ins);
    const n = NORMALS[face];
    const hits = [];
    for (let p = 0; p < N; p++) {
      if (e[p] === 0) continue;
      const slot = POS[p * 24 + e[p]];
      const h = HOME[slot];
      if (h[0] * n[0] + h[1] * n[1] + h[2] * n[2] === 1) hits.push({ piece: p, slot });
    }
    return hits;
  }

  function describeCommutator(found, st, kind) {
    const { S, P: Pm, Q: Qm } = found;
    const insFirst = Pm.length > 1;
    const ins = insFirst ? Pm : Qm;
    const turn = insFirst ? Qm : Pm;
    const face = C.faceOf(turn[0]);
    const fl = FACES[face];
    const hits = insertionInfo(ins, face);
    const hit = hits[0];
    const inSlot = hit ? NAMES[hit.slot] : '?';
    const outSlot = hit ? NAMES[hit.piece] : '?';
    // where the piece that arrives at inSlot after the layer turn comes from
    let from2 = '?';
    if (hit) {
      for (let p = 0; p < 8; p++) {
        if (POS[p * 24 + T[(turn[0] * N + p) * 24]] === hit.slot) from2 = NAMES[p];
      }
    }
    const layer = 'layer ' + pos(fl) + ' (' + FACE_WORD[fl] + ')';
    let h = '';
    h += '<p>A <b>commutator</b> is a sequence of the form <span class="alg">A B A\' B\'</span>, written <span class="alg">[A, B]</span>. ' +
      'It works because parts A and B "overlap" in a single piece only – everything else that A scrambles is put back by A\', and the same goes for B and B\'.</p>';
    h += '<div class="parts">';
    if (S.length) {
      h += '<div class="part"><span class="tag tS">Setup S</span> ' + alg(S) +
        '<br>Moves ' + (kind === 'cycle3' ? 'the three corners' : 'both corners') + ' into positions where a short commutator works: ' +
        (kind === 'cycle3'
          ? 'two corners into ' + layer + ', the third one outside it so that it can be inserted with three moves.'
          : 'both twisted corners into ' + layer + '.') +
        ' At the end the setup is undone (<span class="alg">S\'</span> = ' + alg(C.invertAlg(S)) + ') – so the whole thing is <span class="alg">S [A, B] S\'</span>.</div>';
    } else {
      h += '<div class="part"><span class="tag tS">Setup</span> not needed – the corners already sit in suitable positions.</div>';
    }
    const insText = kind === 'cycle3'
      ? 'a 3-move insertion: in ' + layer + ' it changes a single piece – it puts the corner from position ' + pos(outSlot) + ' into position ' + pos(inSlot) +
        '. The rest of layer ' + fl + ' is left alone (outside it a few pieces are scrambled temporarily).'
      : 'twists the corner at position ' + pos(inSlot) + ' in place by a third of a turn and changes nothing else in ' + layer + ' (the rest of the cube is scrambled temporarily).';
    const turnText = kind === 'cycle3'
      ? 'a turn of layer ' + fl + ': it brings the next corner – the one from position ' + pos(from2) + ' – to position ' + pos(inSlot) + '.'
      : 'a turn of layer ' + fl + ': it brings the second twisted corner (from position ' + pos(from2) + ') to position ' + pos(inSlot) + '.';
    h += '<div class="part"><span class="tag tA">Part A</span> ' + alg(Pm) + '<br>' + (insFirst ? insText : turnText) + '</div>';
    h += '<div class="part"><span class="tag tB">Part B</span> ' + alg(Qm) + '<br>' + (insFirst ? turnText : insText) + '</div>';
    h += '<div class="part"><span class="tag tA2">A\'</span> ' + alg(C.invertAlg(Pm)) + ' &nbsp; <span class="tag tB2">B\'</span> ' + alg(C.invertAlg(Qm)) + '<br>';
    if (kind === 'cycle3') {
      h += insFirst
        ? 'A\' takes out of position ' + pos(inSlot) + ' the corner that has arrived there in the meantime and tidies up everything A scrambled. B\' turns layer ' + fl + ' back.'
        : 'A\' turns layer ' + fl + ' back, B\' takes the inserted corner out and tidies up everything B scrambled.';
      h += ' Result: a clean 3-cycle of three corners; nothing else changes.</div>';
    } else {
      h += insFirst
        ? 'A\' twists the second corner the opposite way and tidies up everything A scrambled. B\' turns layer ' + fl + ' back.'
        : 'A\' turns layer ' + fl + ' back, B\' twists the corner the opposite way and tidies up everything B scrambled.';
      h += ' Result: two corners twisted in opposite directions; nothing else changes.</div>';
    }
    h += '</div>';
    const rawLen = found.raw.length;
    const doneLen = found.moves.length;
    h += '<p>Full notation: <span class="alg">' + (S.length ? '[' + C.algToString(S) + ' : ' : '') + '[' + C.algToString(Pm) + ', ' + C.algToString(Qm) + ']' + (S.length ? ']' : '') + '</span>';
    if (doneLen < rawLen) {
      h += ' = ' + movesWord(rawLen) + ' written out; where the parts meet, adjacent moves of the same face merge or cancel, so only <b>' + movesWord(doneLen) + '</b> are actually made.';
    } else {
      h += ' = <b>' + movesWord(doneLen) + '</b>.';
    }
    h += '</p>';
    return h;
  }

  // =====================================================================================
  // Step 3 after Heise: normal pairs, units and pair 3-cycles
  // =====================================================================================
  // The loose pieces can be split into five corner + edge "units": the column DFR+FR and four in the top layer.
  // A normal pair (Heise: normal-facing) is a joined pair that fits exactly into one unit – precisely the kind that
  // an R move can tuck into the column. So every corner has a single "normal" edge. With two normal pairs the rest
  // of the step happens in units: a U move shifts them around and the pair 3-cycle B R B' U^k B R' B' U^-k
  // cycles three of them (the column, position UFR+UR and one more). Corners ride with the edges, so the pairs hold.
  // Everything is written for the moves R, U; for the moves F, U the mirror image applies.
  const UNIT_SLOTS = [['DFR', 'FR'], ['UFR', 'UR'], ['UFL', 'UF'], ['UBL', 'UL'], ['UBR', 'UB']].map(([c, e]) => ({ c: P[c], e: P[e] }));
  const NORMAL_PAIRS = UNIT_SLOTS.map((s) => PAIRS.findIndex((p) => p.c === s.c && p.e === s.e));
  const RIGHT_BACK = ['DBR', 'DR', 'BR'].map((n) => P[n]);
  // Which corner and which edge sit in which unit (only with the first two layers minus the column solved).
  function unitsOf(st) {
    return UNIT_SLOTS.map((s) => ({
      c: LOOSE_CORNERS.find((c) => POS[c * 24 + st[c]] === s.c),
      e: LOOSE_EDGES.find((e) => POS[e * 24 + st[e]] === s.e),
    }));
  }
  let unitMacros = null;
  function getUnitMacros() {
    if (unitMacros) return unitMacros;
    // where each unit goes after the maneuver
    const permOf = (moves) => {
      const st = C.stateOfAlg(moves);
      return UNIT_SLOTS.map((s) => UNIT_SLOTS.findIndex((x) => x.c === POS[s.c * 24 + st[s.c]] && x.e === POS[s.e * 24 + st[s.e]]));
    };
    const mk = (kind, text) => {
      const moves = text ? C.parseAlg(text) : [];
      return { kind, moves, perm: permOf(moves) };
    };
    const back = { U: "U'", "U'": 'U', U2: 'U2' };
    const turns = ['', 'U', "U'", 'U2'].map((u) => mk('turn', u));
    const cycles = [];
    for (const u of ['U', "U'", 'U2']) {
      cycles.push(mk('cycle', "B R B' " + u + " B R' B' " + back[u])); // column → UFR+UR → another unit → column
      cycles.push(mk('cycle', u + " B R B' " + back[u] + " B R' B'")); // the other way round
    }
    unitMacros = { turns, cycles };
    return unitMacros;
  }
  // The shortest placing of the units: top-face turns and as few pair 3-cycles as possible (one or two nearly always suffice).
  function placeUnits(st) {
    const { turns, cycles } = getUnitMacros();
    const act = (arr, perm) => {
      const out = arr.slice();
      for (let i = 0; i < 5; i++) out[perm[i]] = arr[i];
      return out;
    };
    const home = (arr) => arr.every((e, i) => e === UNIT_SLOTS[i].e);
    const start = unitsOf(st).map((u) => u.e);
    if (start.some((e) => e === undefined)) return null;
    let best = null;
    const seq = [];
    const rec = (arr, left) => {
      for (const tn of turns) {
        const a2 = act(arr, tn.perm);
        if (tn.moves.length) seq.push(tn);
        if (home(a2)) {
          const len = plainLen(seq);
          const nc = seq.filter((x) => x.kind === 'cycle').length;
          // on equal length prefer turning first, so the 3-cycle sends the units straight home
          const score = len * 100 + nc * 10 + (nc && tn.moves.length ? 5 : 0) + seq.length;
          if (!best || score < best.score) best = { score, len, cycles: nc, parts: seq.map((x) => ({ kind: x.kind, moves: x.moves.slice() })) };
        } else if (left > 0) {
          for (const cy of cycles) {
            seq.push(cy);
            rec(act(a2, cy.perm), left - 1);
            seq.pop();
          }
        }
        if (tn.moves.length) seq.pop();
      }
    };
    for (let max = 0; max <= 3 && !best; max++) rec(start, max);
    return best;
  }
  // How a unit is called in the texts: a finished pair by name, otherwise just the edge (the corner next to it rides along).
  const unitName = (u, st) => (u.c !== undefined && st[u.c] === st[u.e] && PAIRS.some((p) => p.c === u.c && p.e === u.e)
    ? 'pair ' + bold(nm(u.c) + '+' + nm(u.e))
    : 'edge ' + pos(NAMES[u.e]));
  const unitPlace = (i) => (i === 0 ? 'column' : 'position ' + bold(nm(UNIT_SLOTS[i].c) + '+' + nm(UNIT_SLOTS[i].e)));
  const unitFrom = (i) => (i === 0 ? 'from the column' : 'from position ' + bold(nm(UNIT_SLOTS[i].c) + '+' + nm(UNIT_SLOTS[i].e)));
  const unitTo = (i) => (i === 0 ? 'into the column' : 'to position ' + bold(nm(UNIT_SLOTS[i].c) + '+' + nm(UNIT_SLOTS[i].e)));
  // For every part of the placing: a name, an instruction without moves and what happens to the units.
  function unitPartNotes(start, parts) {
    let st = Uint8Array.from(start);
    return parts.map((p, idx) => {
      const from = st;
      const name = (u) => unitName(u, from);
      const before = unitsOf(st);
      st = C.applyAlg(Uint8Array.from(st), p.moves);
      const after = unitsOf(st);
      const moved = [];
      for (let i = 0; i < 5; i++) {
        const k = after.findIndex((u) => u.e === before[i].e);
        if (k !== i) moved.push({ u: before[i], from: i, to: k, home: before[i].e === UNIT_SLOTS[k].e });
      }
      const nowHome = moved.filter((x) => x.home).map((x) => name(x.u));
      const allHome = after.every((u, i) => u.e === UNIT_SLOTS[i].e);
      let label;
      let plan;
      let note;
      if (p.kind === 'turn') {
        label = 'top-face turn';
        const last = idx === parts.length - 1;
        plan = last ? 'finish with a turn of the top face' : 'turn the top face so that the remaining units can be cycled through the column';
        note = last
          ? 'turns the top face into place' + (allHome ? ' and everything is home' : '')
          : 'turns the top face' + (nowHome.length ? ': that brings ' + joinAnd(nowHome) + ' home' : '') + '; the pair 3-cycle takes care of the rest';
      } else {
        // order: what leaves the column, what moves across the top, what drops into the column
        const order = [];
        let i = 0;
        do {
          const x = moved.find((y) => y.from === i);
          order.push(x);
          i = x.to;
        } while (i !== 0 && order.length < 3);
        const way = order.map((x) => name(x.u) + ' ' + unitFrom(x.from) + ' ' + unitTo(x.to));
        label = 'pair 3-cycle';
        plan = 'cycle three units with a pair 3-cycle: ' + joinAnd(way);
        note = 'pair 3-cycle: ' + joinAnd(way) + (allHome ? '. That brings everything home' : nowHome.length ? '. That brings ' + joinAnd(nowHome) + ' home' : '');
      }
      return Object.assign({}, p, { label, plan, note });
    });
  }

  // The last corners: none, one commutator (3-cycle or two twisted corners), or two commutators (three twisted corners).
  function cornerPlan(st) {
    const t = init();
    const cc = cornerCase(st);
    if (cc.type === 'solved') return { type: 'solved', bad: [], found: [], moves: [] };
    if (cc.type === 'cycle3' || cc.type === 'twist2') {
      const found = findCommutator(st, cc.type === 'cycle3' ? t.cat3 : t.catTwist);
      return found ? { type: cc.type, bad: cc.bad, found: [found], moves: found.moves } : null;
    }
    if (cc.type === 'twistN' && cc.bad.length === 3) {
      // the first commutator solves corner a and twists corner b over to the other side; two twisted corners b, c remain
      const [a, b] = cc.bad;
      const y = new Uint8Array(N);
      y[a] = st[a];
      for (let s = 1; s < 24; s++) {
        if (POS[b * 24 + s] === b && (TWIST[a * 24 + st[a]] + TWIST[b * 24 + s]) % 3 === 0) y[b] = s;
      }
      const f1 = findCommutator(y, t.catTwist);
      if (!f1) return null;
      const mid = C.applyAlg(Uint8Array.from(st), f1.moves.map((x) => x.m));
      if (cornerCase(mid).type !== 'twist2') return null;
      const f2 = findCommutator(mid, t.catTwist);
      if (!f2) return null;
      return { type: 'twist3', bad: cc.bad, found: [f1, f2], mid, moves: cancelTagged(f1.moves.concat(f2.moves)) };
    }
    return null;
  }

  // Every way through step 3: each normal pair as the first, each other one as the second, plus the placing.
  // Sorted from the shortest. The state must have its edges oriented for the moves R, U.
  function step3Candidates(start) {
    const t = init();
    const RU = movesOfFaces('RU');
    const pairDist = (i, st) => t.pairTab[i][st[PAIRS[i].c] + 24 * st[PAIRS[i].e]];
    // After each pair the right layer must be back: the squares may come apart while a pair is being built, but not for
    // longer – and without that the pieces do not sit in units. (A first pair that leaves the layer turned would save
    // about a move on average, but then the first two layers stay broken until the second pair is done.)
    const backHome = (st) => RIGHT_BACK.every((p) => st[p] === 0);
    const out = [];
    for (const i of NORMAL_PAIRS) {
      const p = PAIRS[i];
      const solA = ida(start, RU, (st) => pairDist(i, st), backHome, 14);
      if (!solA) continue;
      const sA = C.applyAlg(Uint8Array.from(start), solA);
      for (const j of NORMAL_PAIRS) {
        if (j === i) continue;
        const q = PAIRS[j];
        let solB = ida(sA, RU, (st) => Math.max(pairDist(i, st), pairDist(j, st)), backHome, 16);
        if (!solB) continue;
        // prefer the variant where the first pair stays together the whole time (it may cost at most 2 more moves)
        const keep = ida(sA, RU, (st) => (st[p.c] !== st[p.e] ? 99 : pairDist(j, st)), backHome, solB.length + 2);
        if (keep) solB = keep;
        const sB = C.applyAlg(Uint8Array.from(sA), solB);
        const pl = placeUnits(sB);
        if (!pl) continue;
        const end = C.applyAlg(Uint8Array.from(sB), [].concat(...pl.parts.map((x) => x.moves)));
        out.push({ p, q, solA, solB, keptB: !!keep, sA, sB, pl, end, total: solA.length + solB.length + pl.len });
      }
    }
    return out.sort((x, y) => x.total - y.total || x.pl.cycles - y.pl.cycles);
  }
  // Picks the route with which steps 3 and 4 together come out shortest. The pairs must still be reasonably short to build
  // (the first within 6 moves – in practice one insertion of 3 or 4 moves –, the second within 8, or both within 8 together): without that, pair builds of up to seventeen moves showed up, which
  // save on the placing but which a person will not find. The price: steps 3 and 4 are about a move longer on average.
  function bestStep3(start) {
    const all = step3Candidates(start);
    // a longer first pair is fine when it leaves little or nothing to do for the second one
    const findable = (a, b) => (a <= 6 && b <= 8) || a + b <= 8;
    let pool = all.filter((cd) => findable(cd.solA.length, cd.solB.length));
    if (!pool.length) {
      const min = Math.min(...all.map((cd) => cd.solA.length + cd.solB.length));
      pool = all.filter((cd) => cd.solA.length + cd.solB.length <= min + 1);
    }
    let best = null;
    for (const cd of pool) {
      if (best && cd.total >= best.total + best.last) break;
      const cp = cornerPlan(cd.end);
      cd.last = cp ? cp.moves.length : 99;
      if (!best || cd.total + cd.last < best.total + best.last) best = cd;
    }
    return best;
  }

  // =====================================================================================
  // The main solve
  // =====================================================================================
  function solve(scramble, opts) {
    return solveState(C.stateOfAlg(scramble), opts);
  }
  // The same from any (reachable) cube state – parts that are already done come out as steps without moves.
  // opts.match (default: what setMatch chose): the colors between the squares have to match right away – every block is built in its final place and the
  // "Aligning the squares" step is left out. Otherwise (Heise) the squares are only parked in a best-fit position.
  // opts.maxSteps: stop after that many steps (at most 5) – square practice does not need the rest of the solve.
  function solveState(from, opts) {
    const t = init();
    stats.nodes = 0;
    const state = Uint8Array.from(from);
    const steps = [];
    const limit = (opts && opts.maxSteps) || 99;
    const match = opts && opts.match != null ? !!opts.match : matchMode;
    const partial = () => ({ steps, total: steps.reduce((a, s) => a + s.moves.length, 0), nodes: stats.nodes, partial: true });
    const push = (step) => {
      step.moves = step.moves.map((x) => (typeof x === 'number' ? { m: x } : x));
      C.applyAlg(state, step.moves.map((x) => x.m));
      steps.push(step);
    };

    // ---------------- Step 1: four squares ----------------
    // Heise's order: outer, inner, outer, outer. The inner square is a single edge, so it is cheap while the cube
    // is still open (under 2 moves on average); built last it cost over 4 moves and the whole step came out ~0.75 moves worse.
    const built = [];
    // squares that already sit in a best-fit position come out as steps without moves
    const ready = [4, 3, 2, 1].map((n) => fitsNow(state, n, match)).find(Boolean);
    for (let stage = 0; stage < 4; stage++) {
      const before = state.slice();
      // every admissible square with every plan and every best-fit position; the shortest wins
      let plan = null;
      if (ready && stage < ready.ids.length) {
        plan = { q: SQUARES[ready.ids[stage]], stages: [], len: 0 };
      } else {
        for (const cq of nextSquares(built, match)) {
          for (const pl of cq.outer ? SQUARE_PLANS : [null]) plan = squarePlan(t, before, cq, built, pl, plan, match);
        }
      }
      if (!plan) throw new Error('Step 1: no solution found');
      plan.match = match;
      const q = plan.q;
      const stages = squareStageNotes(before, plan, built);
      const tagged = eoTagged(stages.filter((s) => s.moves.length));
      const sol = tagged.moves;
      built.push(q.id);
      const after = C.applyAlg(before.slice(), sol.map((x) => x.m));
      const k = squareTurn(q, after);
      const fit = fitOf(built, after);
      const fc = COL[q.face];
      let html = '';
      if (stage === 0) {
        html += '<p>The Heise method starts by building <b>four squares</b> that share one color – here yellow (the bottom face). ' +
          'Three squares are <b>outer</b>: a 1×2×2 block made of a side-face center, a corner and two edges. One is <b>inner</b>: just an edge between two centers; it is built second. ' +
          'A square holds together at its center, so a turn of its face moves it as a whole.</p>' +
          (match
            ? '<p>Here every square goes <b>straight into its final place</b>, so the colors match from the start and the solved part grows as one block: ' +
              'the first square and the inner one make a <b>2×2×2 block</b>, the third square extends it to <b>2×2×3</b> and the fourth completes the first two layers minus one column. ' +
              '(Heise himself only parks the squares in a best-fit position, with the colors between them possibly off, and aligns them at the start of step 2. ' +
              'That is what this page does when “Match colors between squares” is switched off.)</p>'
            : '<p>A finished square is parked in a <b>best-fit position</b>: turned so that it sits snugly against what is already built. ' +
              'The first square and the inner one make a <b>2×2×2 block</b>, the third square extends it to <b>2×2×3</b> and the fourth fills in the rest. ' +
              'Only the shape matters – the colors between the squares <b>do not have to match</b> yet. Step 2 starts by turning every square into its final place.</p>') +
          '<p>An outer square is made in three stages: a <b>corner + edge pair</b>, the <b>second edge to the center</b>, and <b>joining</b> the two. ' +
          'In each stage the pieces are first <b>aligned</b> – set up so that a single move joins them – and then joined with that move. ' +
          (match
            ? 'When the finished square still sits turned at its center, a last turn of its face drops it <b>into place</b>.</p>'
            : 'When the finished square does not sit against the block yet, a turn or two of the faces <b>fits</b> it.</p>');
      }
      if (q.outer) {
        html += '<p>I am building <b>square ' + (stage + 1) + '</b> at the ' + fc.m + ' center (face ' + pos(q.face) + '): ' +
          pc(q.pieces[0]) + ', ' + pc(q.pieces[1]) + ' and ' + pc(q.pieces[2]) + '.</p>';
      } else {
        html += '<p>The second square is the <b>inner</b> one: it is just ' + pc(q.pieces[0]) + ' placed next to the ' + fc.m + ' center (face ' + pos(q.face) + '). ' +
          (SQUARES[built[0]].names[0].includes(q.face)
            ? 'It is the bottom edge that corner ' + pos(SQUARES[built[0]].names[0]) + ' of the first square still misses, so the two squares can make a 2×2×2 block. '
            : 'In the solved cube it is not a neighbor of the first square. But turned with its face, the first square fits against it as a 2×2×2 block all the same – with the colors between the two off until step 2. ') +
          'It comes right after the first square: it is a single edge, and later it would have to be worked in around every finished square.</p>';
      }
      if (!sol.length) {
        html += '<p>This square is already built – no move needed.</p>';
      } else {
        html += '<ol>' + stages.map((s) => '<li>' + (s.moves.length ? alg(s.moves) + ' – ' : '') + s.note + '</li>').join('') + '</ol>';
        if (sol.length < stages.reduce((a, s) => a + s.moves.length, 0)) {
          html += '<p>Adjacent moves of the same face merge, so altogether it is ' + alg(sol.map((x) => x.m)) + '.</p>';
        }
      }
      const turned = fit ? fit.ks.filter((x) => x > 0).length : 0;
      if (stage === 0) {
        html += k === 0
          ? '<p>The square sits right in its final place.</p>'
          : '<p>The square holds together at its center; it is just turned by a ' + (k === 2 ? 'half turn' : 'quarter turn') + ' of face ' + pos(q.face) + '. That is fine for now.</p>';
      } else if (!fit) {
        html += '<p>The squares hold together at their centers.</p>';
      } else if (stage < 3) {
        const block = stage === 1 ? '2×2×2 block' : '2×2×3 block';
        html += fit.debt === 0
          ? '<p>The ' + (stage === 1 ? 'two' : 'three') + ' squares now form a <b>' + block + '</b>, already in its final place.</p>'
          : '<p>The ' + (stage === 1 ? 'two' : 'three') + ' squares now sit together as a <b>' + block + '</b>; ' +
            'the colors between the squares do not match yet. Step 2 straightens that out.</p>';
      } else {
        html += fit.debt === 0
          ? '<p>All four squares are in their final places.</p>'
          : '<p>All four squares hold together in a best-fit position; ' + (turned === 1 ? 'one of them is' : turned + ' of them are') + ' still turned. Step 2 starts by aligning them.</p>';
        if (match) {
          html += '<p>The result is the <b>first two layers minus one column</b> (missing: ' + pc(P.DFR) + ' and ' + pc(P.FR) +
            '). This open column at the front right is called the <i>free column</i> – everything that follows works through it.</p>';
        }
      }
      push({
        group: 1,
        kind: 'square',
        square: q.id,
        turn: k,
        fit: fit ? { ks: fit.ks, debt: fit.debt } : null,
        stages,
        tagLabels: tagged.labels,
        title: q.outer ? 'Square ' + (stage + 1) + ' – ' + fc.m + ' (' + q.names.join(', ') + ')' : 'Square ' + (stage + 1) + ' – inner (edge ' + q.names[0] + ')',
        html,
        moves: sol,
        highlight: q.pieces.slice(),
      });
      if (steps.length >= limit) return partial();
    }

    // ---------------- Step 2a: aligning the squares ----------------
    if (!match) {
      const sol = alignMoves(state, built, 8);
      if (!sol) throw new Error('Step 2: the squares cannot be aligned');
      let html = '<p>All four squares hold together at their centers. Now I <b>align</b> them: the side faces are turned so that every square drops into its final place and the colors match.</p>';
      if (sol.length) {
        const x = state.slice();
        html += '<ul>' + sol.map((m) => {
          const fl = FACES[C.faceOf(m)];
          const q = SQUARES[built.find((id) => SQUARES[id].face === fl)];
          C.applyAlg(x, [m]);
          const name = 'the ' + (q.outer ? COL[fl].m : 'inner') + ' square';
          return '<li><span class="alg">' + C.moveName(m) + '</span> – ' +
            (q.pieces.every((p) => x[p] === 0) ? 'brings ' + name + ' home' : 'turns ' + name + ' out of the way') + ' (face ' + fl + ')</li>';
        }).join('') + '</ul>';
      } else {
        html += '<p>The squares are already aligned – no move needed.</p>';
      }
      html += '<p>The result is the <b>first two layers minus one column</b> (missing: ' + pc(P.DFR) + ' and ' + pc(P.FR) +
        '). This open column at the front right is called the <i>free column</i> – everything that follows works through it.</p>';
      push({ group: 2, kind: 'align', title: 'Aligning the squares', html, moves: sol, highlight: F2L.slice() });
    }
    if (steps.length >= limit) return partial();

    // ---------------- Step 2b: edge orientation (Heise: no incorrect edge may remain) ----------------
    {
      const bad = incorrectEdges(state);
      const parts = eoPartNotes(state, orientEdges(state).parts);
      const tagged = eoTagged(parts);
      const col = columnEdge(state);
      let html = '<p>Five edges remain. Heise sorts them into three kinds:</p><ul>' +
        '<li><b>correct</b> – a white edge in the top layer with white facing up;</li>' +
        '<li><b>incorrect</b> – a white edge in the top layer with white on the side;</li>' +
        '<li><b>neutral</b> – the edge in the free column, whichever way it is flipped.</li></ul>' +
        '<p>The goal is to leave <b>no incorrect edge</b>. The remaining edges can then be solved with just two faces: the top one and either the right or the front one.</p>';
      if (bad.length) {
        html += '<p>Incorrect right now: ' + joinAnd(bad.map((e) => pc(e) + ' at position ' + pos(slotName(e, state)))) + '. The column holds ' + pc(col) + '.</p>' +
          '<p>An edge is not fixed by flipping it in place but by swapping it through the column. A <b>simple swap</b> (<span class="alg">R U R\'</span> or <span class="alg">F\' U F</span>, with the middle move as needed) ' +
          'takes the edge out of the column up to the top and puts another one in. A <b>criss/cross</b> (<span class="alg">F R\' F\' R</span> or <span class="alg">R\' F R F\'</span>) fixes the edges crowded around the free column all at once.</p>' +
          '<ol>' + parts.map((p) => '<li>' + alg(p.moves) + ' – ' + p.note + '</li>').join('') + '</ol>';
        if (tagged.moves.length < parts.reduce((a, p) => a + p.moves.length, 0)) {
          html += '<p>Adjacent moves of the same face merge, so altogether it is ' + alg(tagged.moves.map((x) => x.m)) + '.</p>';
        }
      } else {
        html += '<p>No incorrect edge is left – no move needed.</p>';
      }
      const end = C.applyAlg(state.slice(), tagged.moves.map((x) => x.m));
      html += '<p>' + frameNote(end) + '</p>';
      push({
        group: 2, kind: 'eo', bad, parts, tagLabels: tagged.labels, title: 'Edge orientation', html, moves: tagged.moves,
        highlight: bad.length ? bad.concat(bad.includes(col) ? [] : [col]) : LOOSE_EDGES.slice(),
      });
    }
    if (steps.length >= limit) return partial();

    // ---------------- Step 3: 5 edges + 2 corners the "two pairs" way ----------------
    // If the edges only fit the moves F, U, the mirror image (w) is solved and the result is converted back.
    const frame3 = frameOf(state);
    if (!frame3.ru && !frame3.fu) throw new Error('Step 3: an incorrectly oriented edge is left');
    const mir = !frame3.ru;
    const w = mir ? mirrorState(state) : state.slice();
    const push3 = (step) => {
      C.applyAlg(w, step.moves.map((x) => (typeof x === 'number' ? x : x.m)));
      step.frame = mir ? 'FU' : 'RU';
      if (mir) {
        const pr = (x) => ({ c: MIR_PIECE[x.c], e: MIR_PIECE[x.e] });
        step.moves = step.moves.map((x) => (typeof x === 'number' ? mirrorMove(x) : { m: mirrorMove(x.m), tag: x.tag }));
        step.highlight = step.highlight.map((p) => MIR_PIECE[p]);
        if (step.pair) step.pair = pr(step.pair);
        if (step.first) step.first = pr(step.first);
        if (step.pairs) step.pairs = step.pairs.map(pr);
        if (step.free) step.free = step.free.map((p) => MIR_PIECE[p]);
        if (step.parts) step.parts = step.parts.map((p) => Object.assign({}, p, { moves: p.moves.map(mirrorMove) }));
      }
      push(step);
    };
    flipText(mir, () => {
      const fw = frameWords();
      const cd = bestStep3(w);
      if (!cd) throw new Error('Step 3: no solution found');
      stats.keptB = (stats.keptB || 0) + (cd.keptB ? 1 : 0);
      stats.cycles = stats.cycles || [0, 0, 0, 0];
      stats.cycles[cd.pl.cycles]++;

      // Which piece the last move "brings" to the other one
      const joinNote = (from, sol, pr) => {
        if (!sol.length) return '';
        // the pair may be joined earlier and the last moves only put the layer back
        let n = sol.length;
        while (n > 1 && (() => {
          const s = C.applyAlg(from.slice(), sol.slice(0, n - 1));
          return s[pr.c] === s[pr.e];
        })()) n--;
        const last = sol[n - 1];
        const prev = C.applyAlg(from.slice(), sol.slice(0, n - 1));
        const nv = NORMALS[C.faceOf(last)];
        const inLayer = (x) => {
          const h = HOME[POS[x * 24 + prev[x]]];
          return h[0] * nv[0] + h[1] * nv[1] + h[2] * nv[2] === 1;
        };
        const ci = inLayer(pr.c);
        const ei = inLayer(pr.e);
        if (ci === ei) return '';
        return ' The move <span class="alg">' + mvName(last) + '</span> brings ' + (ci ? 'the corner to the edge' : 'the edge to the corner') + ' and the pair is joined' +
          (n < sol.length ? '; the remaining moves put the ' + fw.acc + ' back.' : '.');
      };
      const where = (pr, st) => 'The corner is now at position ' + pos(slotName(pr.c, st)) + ', the edge at position ' + pos(slotName(pr.e, st)) + '.';
      const pairTitle = (pr) => 'corner ' + nm(pr.c) + ' + edge ' + nm(pr.e);

      // --- 3a
      let html = '<p>Five edges and five corners remain. No edge is incorrect, so the pairs can be built with the moves <span class="alg">' + fw.face + '</span> and <span class="alg">U</span> alone' +
        (mir ? ' – this time with the front face, because the edge in the column has its white sticker on the right. It is the mirror image of the more usual situation with the moves R and U' : '') + '. ' +
        'A U move breaks nothing that is finished; an ' + fw.face + ' move temporarily lifts the ' + fw.column + ', so the ' + fw.nom + ' gets turned back before a pair counts as done.</p>' +
        '<p>The corners are not solved separately. A corner is attached to the edge it belongs with and from then on travels with it as one piece – a <b>pair</b>. ' +
        'Once all the edges are in place, both corners from the pairs will be too. The remaining three corners wait for the commutator.</p>' +
        '<p>I only build <b>normal pairs</b> – those that an ' + fw.face + ' move can tuck into the free column. Every corner has exactly one such edge: ' +
        joinAnd(UNIT_SLOTS.map((s) => bold(nm(s.c) + '+' + nm(s.e)))) + '. With two normal pairs the placing that follows is easiest.</p>' +
        '<p><b>First pair:</b> ' + pc(cd.p.c) + ' and ' + pc(cd.p.e) + '. ' + where(cd.p, w) + '</p>';
      html += cd.solA.length
        ? '<p>I bring the pieces next to each other so that they touch with matching colors.' + joinNote(w, cd.solA, cd.p) + '</p>'
        : '<p>They are already joined – no move needed.</p>';
      if (cd.solA.length) html += '<p>The first two layers are whole again before the second pair starts.</p>';
      html += '<p>I picked this pair (and the second one in the next sub-step) because with them the rest of the solve comes out shortest.</p>';
      push3({ group: 3, kind: 'pairA', pair: cd.p, title: 'First pair – ' + pairTitle(cd.p), html, moves: cd.solA, highlight: [cd.p.c, cd.p.e] });

      // --- 3b
      html = '<p><b>Second pair:</b> ' + pc(cd.q.c) + ' and ' + pc(cd.q.e) + '. ' + where(cd.q, w) + '</p>';
      if (cd.solB.length) {
        html += '<p>' + (cd.keptB
          ? 'The first pair stays together the whole time: I only turn a layer that holds all of it or none of it.'
          : 'The first pair comes apart for a moment along the way but holds again at the end.') + joinNote(w, cd.solB, cd.q) + '</p>';
      } else {
        html += '<p>They are already joined and the ' + fw.nom + ' is in place – no move needed.</p>';
      }
      html += '<p>' + (cd.solB.length ? 'At the end the ' + fw.nom + ' is back in place. ' : '') + 'Both pairs are normal, so each sits either in the column or in the top layer.</p>';
      push3({ group: 3, kind: 'pairB', pair: cd.q, first: cd.p, kept: cd.keptB, title: 'Second pair – ' + pairTitle(cd.q), html, moves: cd.solB, highlight: [cd.p.c, cd.p.e, cd.q.c, cd.q.e] });

      // --- 3c
      const free = LOOSE_EDGES.filter((e) => e !== cd.p.e && e !== cd.q.e);
      const parts = unitPartNotes(w, cd.pl.parts);
      const tagged = eoTagged(parts);
      const units = unitsOf(w);
      html = '<p>What is left is to place both pairs and the three loose edges: ' + joinAnd(free.map((e) => pos(NAMES[e]))) + '.</p>' +
        '<p>I read the loose pieces as five corner + edge <b>units</b>: the column and four positions in the top layer. Two units are finished pairs; in the other three only the edge matters – the corner next to it rides along.</p>' +
        '<ul>' + units.map((u, i) => '<li>' + unitPlace(i) + ': ' + unitName(u, w) + (u.e === UNIT_SLOTS[i].e ? ' – home' : ' – goes ' + unitTo(UNIT_SLOTS.findIndex((s) => s.e === u.e))) + '</li>').join('') + '</ul>';
      if (!parts.length) {
        html += '<p>Everything is already in place – no move needed.</p>';
      } else {
        if (cd.pl.cycles) {
          html += '<p>A U move shifts the four top units around. A <b>pair 3-cycle</b> cycles three units and leaves the rest alone: ' +
            alg(C.parseAlg("B R B'")) + ' takes the unit out of the column ' + unitTo(1) + ' and changes nothing else on top, a U move brings another unit over, ' +
            alg(C.parseAlg("B R' B'")) + ' drops it into the column, and the opposite U move restores the top face. The corners ride with the edges, so the pairs stay together.</p>';
        }
        html += '<ol>' + parts.map((p) => '<li>' + alg(p.moves) + ' – ' + p.note + '</li>').join('') + '</ol>';
        if (tagged.moves.length < parts.reduce((a, p) => a + p.moves.length, 0)) {
          html += '<p>Adjacent moves of the same face merge, so altogether it is ' + alg(tagged.moves.map((x) => x.m)) + '.</p>';
        }
      }
      const cc = cornerCase(cd.end);
      html += '<p>All edges are now in place, and so are corners ' + pos(NAMES[cd.p.c]) + ' and ' + pos(NAMES[cd.q.c]) + '.' +
        (cc.type === 'solved' ? ' This time the remaining three corners came out solved as well.' : '') + '</p>';
      push3({
        group: 3,
        kind: 'place',
        pairs: [cd.p, cd.q],
        free,
        parts,
        cycles: cd.pl.cycles,
        tagLabels: tagged.labels,
        title: 'Placing the pairs and edges',
        html,
        moves: tagged.moves,
        highlight: LOOSE_EDGES.concat([cd.p.c, cd.q.c]),
      });
    });

    // ---------------- Step 4: the last 3 corners ----------------
    {
      const plan = cornerPlan(state);
      if (!plan) throw new Error('Step 4: commutator not found');
      const kind = plan.type;
      const twistNote = (p, st) => pc(p) + ' (' + (TWIST[p * 24 + st[p]] === 1 ? 'clockwise' : 'counterclockwise') + ')';
      if (kind === 'solved') {
        push({
          group: 4,
          kind: 'last',
          title: 'Last three corners – nothing to solve',
          html: '<p>All corners are already in place; no commutator is needed this time.</p>',
          moves: [],
          highlight: [],
        });
      } else if (kind === 'twist3') {
        const [f1, f2] = plan.found;
        const html = '<p>All corners are in their positions, but three are twisted in the same direction: ' + joinAnd(plan.bad.map((p) => twistNote(p, state))) +
          '. A twisting commutator can only twist two corners in opposite directions, so two are needed, one after the other.</p>' +
          '<p>The <b>first commutator</b> solves ' + pc(plan.bad[0]) + ' and twists ' + pc(plan.bad[1]) + ' over to the other side:</p>' + describeCommutator(f1, state, 'twist2') +
          '<p>The <b>second commutator</b> solves the remaining two corners:</p>' + describeCommutator(f2, plan.mid, 'twist2');
        push({ group: 4, kind: 'last', title: 'Three twisted corners – two commutators', html, moves: plan.moves, highlight: plan.bad.slice() });
      } else {
        const found = plan.found[0];
        let html = '';
        if (kind === 'cycle3') {
          html += '<p>Three corners remain that need to swap places (a 3-cycle): ' +
            joinAnd(plan.bad.map((p) => pc(p) + ' is at position ' + pos(slotName(p, state)))) + '.</p>';
        } else {
          html += '<p>All corners are in their positions, but two are twisted: ' + joinAnd(plan.bad.map((p) => twistNote(p, state))) +
            '. Two corners can only be twisted in opposite directions – and that is exactly what a "twisting" commutator does.</p>';
        }
        html += describeCommutator(found, state, kind);
        push({
          group: 4,
          kind: 'last',
          title: kind === 'cycle3' ? 'Last three corners – commutator' : 'Two twisted corners – commutator',
          html,
          moves: found.moves,
          highlight: plan.bad.slice(),
          commutator: { S: found.S, A: found.P, B: found.Q },
        });
      }
    }

    if (!C.isSolved(state)) throw new Error('Internal error: the cube is not solved');
    return { steps, match, total: steps.reduce((a, s) => a + s.moves.length, 0), nodes: stats.nodes };
  }

  const GROUPS = {
    1: 'Step 1 · Four squares',
    2: 'Step 2 · Aligning the squares and orienting edges',
    3: 'Step 3 · Five edges and two corners',
    4: 'Step 4 · Last three corners',
  };

  const groupTitle = (g, match = matchMode) => (g === 2 && match ? 'Step 2 · Orienting edges' : GROUPS[g]);

  const Solver = {
    solve, solveState, init, GROUPS, groupTitle, setMatch, match: () => matchMode,
    _internal: {
      findCommutator, cornerCase, cancelTagged, insertionInfo, stats,
      SQUARES, DECOMPS, squareTurn, nextSquares, fitTargets, fitOf, fitsNow, chainsOf, alignMoves, F2L, LOOSE_EDGES, LOOSE_CORNERS, PAIRS,
      UNIT_SLOTS, NORMAL_PAIRS, unitsOf, getUnitMacros, placeUnits, unitPartNotes, unitName, unitPlace, unitTo, cornerPlan, step3Candidates, bestStep3,
      edgeClass, incorrectEdges, frameOf, eoGoal, columnEdge, orientEdges, eoPartNotes, eoTagged, frameNote, shortestStep2, CLASS_WORD, edgeColors,
      mirror: { state: mirrorState, move: mirrorMove, piece: MIR_PIECE, name: mirrorName, flipText },
      text: { COL, FACE_WORD, colors, pos, pc, slotName, alg, joinAnd, movesWord, frameWords },
    },
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = Solver;
  else root.HeiseSolver = Solver;
})(typeof window !== 'undefined' ? window : globalThis);
