/*
 * Model of the Rubik's cube.
 *
 * Every movable piece (8 corners + 12 edges) has a state 0..23 = the index of one of the 24 rotations
 * of the cube, the one that carries the piece from its home position to its current position and orientation.
 * State 0 = the piece is home and correctly oriented. State of the whole cube = Uint8Array(20).
 *
 * Coordinates: x = R(+)/L(-), y = U(+)/D(-), z = F(+)/B(-).
 */
(function (root) {
  'use strict';

  const FACES = ['U', 'R', 'F', 'D', 'L', 'B'];
  const NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];

  // ---- 3x3 matrices (row-major) ------------------------------------------------
  function mmul(a, b) {
    const r = new Array(9);
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        r[i * 3 + j] = a[i * 3] * b[j] + a[i * 3 + 1] * b[3 + j] + a[i * 3 + 2] * b[6 + j];
      }
    }
    return r;
  }
  function mvec(m, v) {
    return [
      m[0] * v[0] + m[1] * v[1] + m[2] * v[2],
      m[3] * v[0] + m[4] * v[1] + m[5] * v[2],
      m[6] * v[0] + m[7] * v[1] + m[8] * v[2],
    ];
  }
  function cross(a, b) {
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  }
  // Clockwise quarter turn as seen from outside, looking at the face with normal n: v' = n(n·v) − n×v
  function quarter(n) {
    const m = new Array(9);
    for (let j = 0; j < 3; j++) {
      const e = [0, 0, 0];
      e[j] = 1;
      const d = n[0] * e[0] + n[1] * e[1] + n[2] * e[2];
      const c = cross(n, e);
      for (let i = 0; i < 3; i++) m[i * 3 + j] = n[i] * d - c[i];
    }
    return m;
  }

  // ---- 24 rotations --------------------------------------------------------------
  const ROT = [];
  const rotIndex = new Map();
  (function () {
    const gens = [quarter(NORMALS[0]), quarter(NORMALS[1]), quarter(NORMALS[2])];
    const id = [1, 0, 0, 0, 1, 0, 0, 0, 1];
    ROT.push(id);
    rotIndex.set(id.join(','), 0);
    for (let i = 0; i < ROT.length; i++) {
      for (const g of gens) {
        const m = mmul(g, ROT[i]);
        const k = m.join(',');
        if (!rotIndex.has(k)) {
          rotIndex.set(k, ROT.length);
          ROT.push(m);
        }
      }
    }
  })();
  const MUL = new Uint8Array(24 * 24); // MUL[a*24+b] = index(ROT[a]·ROT[b])
  for (let a = 0; a < 24; a++) {
    for (let b = 0; b < 24; b++) MUL[a * 24 + b] = rotIndex.get(mmul(ROT[a], ROT[b]).join(','));
  }
  // FACE_ROT[f][k] = index of the rotation by (k+1) clockwise quarter turns around face f
  const FACE_ROT = NORMALS.map((n) => {
    const q = quarter(n);
    const q2 = mmul(q, q);
    const q3 = mmul(q2, q);
    return [q, q2, q3].map((m) => rotIndex.get(m.join(',')));
  });

  // ---- pieces ------------------------------------------------------------------
  const CORNER_NAMES = ['UFR', 'UFL', 'UBL', 'UBR', 'DFR', 'DFL', 'DBL', 'DBR'];
  const EDGE_NAMES = ['UF', 'UL', 'UB', 'UR', 'DF', 'DL', 'DB', 'DR', 'FR', 'FL', 'BL', 'BR'];
  const NAMES = CORNER_NAMES.concat(EDGE_NAMES);
  const N = NAMES.length; // 20
  const INDEX = {};
  NAMES.forEach((n, i) => (INDEX[n] = i));
  const HOME = NAMES.map((name) => {
    const v = [0, 0, 0];
    for (const ch of name) {
      const n = NORMALS[FACES.indexOf(ch)];
      v[0] += n[0];
      v[1] += n[1];
      v[2] += n[2];
    }
    return v;
  });
  const slotOfVec = new Map();
  HOME.forEach((v, i) => slotOfVec.set(v.join(','), i));

  // POS[p*24+s] = index of the piece whose home position piece p in state s currently occupies
  const POS = new Uint8Array(N * 24);
  for (let p = 0; p < N; p++) {
    for (let s = 0; s < 24; s++) POS[p * 24 + s] = slotOfVec.get(mvec(ROT[s], HOME[p]).join(','));
  }

  // ---- moves -------------------------------------------------------------------
  // move m = face*3 + k; k=0: clockwise, k=1: 180°, k=2: counterclockwise
  const T = new Uint8Array(18 * N * 24); // T[(m*20+p)*24+s] = new state of piece p
  for (let f = 0; f < 6; f++) {
    const n = NORMALS[f];
    for (let k = 0; k < 3; k++) {
      const m = f * 3 + k;
      const q = FACE_ROT[f][k];
      for (let p = 0; p < N; p++) {
        for (let s = 0; s < 24; s++) {
          const pos = mvec(ROT[s], HOME[p]);
          const inLayer = pos[0] * n[0] + pos[1] * n[1] + pos[2] * n[2] === 1;
          T[(m * N + p) * 24 + s] = inLayer ? MUL[q * 24 + s] : s;
        }
      }
    }
  }

  function solved() {
    return new Uint8Array(N);
  }
  function applyMove(state, m) {
    const base = m * N;
    for (let p = 0; p < N; p++) state[p] = T[(base + p) * 24 + state[p]];
    return state;
  }
  function applyAlg(state, moves) {
    for (let i = 0; i < moves.length; i++) applyMove(state, moves[i]);
    return state;
  }
  function stateOfAlg(moves) {
    return applyAlg(solved(), moves);
  }
  // Applies to state t the "operation" given by state s (i.e. the moves that turn a solved cube into s).
  function compose(t, s) {
    const r = new Uint8Array(N);
    for (let p = 0; p < N; p++) r[p] = MUL[s[POS[p * 24 + t[p]]] * 24 + t[p]];
    return r;
  }
  function isSolved(state) {
    for (let p = 0; p < N; p++) if (state[p] !== 0) return false;
    return true;
  }

  // ---- move notation -----------------------------------------------------------
  const SUFFIX = ['', '2', "'"];
  function moveName(m) {
    return FACES[(m / 3) | 0] + SUFFIX[m % 3];
  }
  function algToString(moves) {
    return moves.map(moveName).join(' ');
  }
  function parseAlg(str) {
    const out = [];
    const tokens = str.replace(/[()\[\],:]/g, ' ').trim().split(/\s+/).filter(Boolean);
    for (const tok of tokens) {
      const mt = /^([URFDLB])(2'|'2|2|'|)$/.exec(tok.replace(/[’`´]/g, "'"));
      if (!mt) throw new Error('Unknown move: "' + tok + '"');
      const f = FACES.indexOf(mt[1]);
      const k = mt[2].indexOf('2') >= 0 ? 1 : mt[2] === "'" ? 2 : 0;
      out.push(f * 3 + k);
    }
    return out;
  }
  function invertMove(m) {
    return m - (m % 3) + (2 - (m % 3));
  }
  function invertAlg(moves) {
    return moves.slice().reverse().map(invertMove);
  }
  function faceOf(m) {
    return (m / 3) | 0;
  }
  function randomScramble(len) {
    const out = [];
    let last = -1;
    let prev = -1;
    while (out.length < (len || 25)) {
      const f = (Math.random() * 6) | 0;
      if (f === last) continue;
      if (f % 3 === last % 3 && f === prev) continue; // e.g. U D U
      out.push(f * 3 + ((Math.random() * 3) | 0));
      prev = last;
      last = f;
    }
    return out;
  }

  // ---- orientation --------------------------------------------------------------
  // An edge is "good" if it can be brought home without quarter turns of F and B (e.g. using only R and U moves).
  const GOOD = new Uint8Array(N * 24);
  (function () {
    const allowed = [];
    for (let m = 0; m < 18; m++) {
      const f = FACES[faceOf(m)];
      if ((f === 'F' || f === 'B') && m % 3 !== 1) continue;
      allowed.push(m);
    }
    for (let p = 8; p < N; p++) {
      const seen = new Uint8Array(24);
      const queue = [0];
      seen[0] = 1;
      while (queue.length) {
        const s = queue.pop();
        for (const m of allowed) {
          const t = T[(m * N + p) * 24 + s];
          if (!seen[t]) {
            seen[t] = 1;
            queue.push(t);
          }
        }
      }
      for (let s = 0; s < 24; s++) GOOD[p * 24 + s] = seen[s];
    }
  })();
  // Corner twist: 0 = the U/D sticker is on the U/D face, 1 = twisted clockwise, 2 = counterclockwise.
  const TWIST = new Uint8Array(8 * 24);
  for (let p = 0; p < 8; p++) {
    for (let s = 0; s < 24; s++) {
      const pos = mvec(ROT[s], HOME[p]);
      const v = mvec(ROT[s], [0, HOME[p][1], 0]);
      const prod = pos[0] * pos[1] * pos[2];
      let o = 0;
      if (v[0] !== 0) o = prod > 0 ? 1 : 2;
      else if (v[2] !== 0) o = prod > 0 ? 2 : 1;
      TWIST[p * 24 + s] = o;
    }
  }

  const Cube = {
    FACES, NORMALS, ROT, MUL, FACE_ROT, NAMES, CORNER_NAMES, EDGE_NAMES, INDEX, HOME, POS, T, N,
    GOOD, TWIST,
    mvec, mmul,
    solved, applyMove, applyAlg, stateOfAlg, compose, isSolved,
    moveName, algToString, parseAlg, invertMove, invertAlg, faceOf, randomScramble,
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = Cube;
  else root.Cube = Cube;
})(typeof window !== 'undefined' ? window : globalThis);
