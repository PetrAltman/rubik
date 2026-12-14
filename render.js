/*
 * 3D rendering of the cube in WebGL: 26 rounded cubies, stickers drawn in the fragment shader,
 * layer turn animation, camera rotation by mouse/finger and highlighting of selected pieces.
 */
(function (root) {
  'use strict';
  const C = root.Cube;

  const STICKER = {
    U: [0.96, 0.96, 0.95],
    D: [1.0, 0.82, 0.0],
    F: [0.0, 0.6, 0.3],
    B: [0.05, 0.3, 0.72],
    R: [0.76, 0.1, 0.16],
    L: [1.0, 0.4, 0.02],
  };
  const css = (c) => 'rgb(' + c.map((x) => Math.round(x * 255)).join(',') + ')';
  // order of directions in the uColors uniform: +x, -x, +y, -y, +z, -z
  const DIRS = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]];
  const DIR_FACE = ['R', 'L', 'U', 'D', 'F', 'B'];

  // orientation of the letters on the centers (world space): on the side faces "up" is the y axis
  const LABEL_RIGHT = [[0, 0, -1], [0, 0, 1], [1, 0, 0], [1, 0, 0], [1, 0, 0], [-1, 0, 0]];
  const LABEL_UP = [[0, 1, 0], [0, 1, 0], [0, 0, -1], [0, 0, 1], [0, 1, 0], [0, 1, 0]];

  // the "right" and "down" directions on the unfolded net for each face (in world coordinates)
  const NET_RIGHT = { F: [1, 0, 0], R: [0, 0, -1], B: [-1, 0, 0], L: [0, 0, 1], U: [1, 0, 0], D: [1, 0, 0] };
  const NET_DOWN = { F: [0, -1, 0], R: [0, -1, 0], B: [0, -1, 0], L: [0, -1, 0], U: [0, 0, 1], D: [0, 0, -1] };

  const HALF = 0.475;
  const BEVEL = 0.075;

  const VS = `
    attribute vec3 aPos;
    attribute vec3 aNormal;
    uniform mat4 uViewProj;
    uniform mat3 uRot;
    uniform vec3 uOffset;
    varying vec3 vLocal;
    varying vec3 vNormal;
    varying vec3 vWorld;
    void main() {
      vLocal = aPos;
      vec3 w = uRot * (aPos + uOffset);
      vWorld = w;
      vNormal = uRot * aNormal;
      gl_Position = uViewProj * vec4(w, 1.0);
    }`;
  const FS = (deriv) => `
    ${deriv ? '#extension GL_OES_standard_derivatives : enable' : ''}
    precision highp float;
    varying vec3 vLocal;
    varying vec3 vNormal;
    varying vec3 vWorld;
    uniform vec3 uColors[6];
    uniform float uDim;
    uniform float uGlow;
    uniform vec3 uEye;
    uniform vec3 uLight;
    uniform sampler2D uAtlas;
    uniform float uLabel;
    uniform vec3 uCenter;
    uniform vec3 uLabelRight;
    uniform vec3 uLabelUp;
    uniform vec3 uLabelDir;
    uniform float uLabelMix;
    uniform mat3 uRot;
    uniform vec3 uOffset;
    uniform float uArrow;
    uniform vec3 uArrowAxis;
    void main() {
      vec3 a = abs(vLocal);
      vec2 uv;
      vec3 col;
      vec3 fdir;
      if (a.x >= a.y && a.x >= a.z) { uv = vLocal.yz; col = vLocal.x > 0.0 ? uColors[0] : uColors[1]; fdir = vec3(sign(vLocal.x), 0.0, 0.0); }
      else if (a.y >= a.z) { uv = vLocal.xz; col = vLocal.y > 0.0 ? uColors[2] : uColors[3]; fdir = vec3(0.0, sign(vLocal.y), 0.0); }
      else { uv = vLocal.xy; col = vLocal.z > 0.0 ? uColors[4] : uColors[5]; fdir = vec3(0.0, 0.0, sign(vLocal.z)); }
      vec2 dd = abs(uv) - vec2(${(HALF - BEVEL - 0.012 - 0.07).toFixed(4)});
      float d = length(max(dd, 0.0)) + min(max(dd.x, dd.y), 0.0) - 0.07;
      float aa = ${deriv ? 'fwidth(d)' : '0.008'};
      float mask = col.r < 0.0 ? 0.0 : 1.0 - smoothstep(-aa, aa, d);

      vec3 N = normalize(vNormal);
      vec3 V = normalize(uEye - vWorld);
      vec3 L = normalize(uLight);
      float diff = max(dot(N, L), 0.0);
      float spec = pow(max(dot(N, normalize(L + V)), 0.0), 60.0);
      float fres = pow(1.0 - max(dot(N, V), 0.0), 3.0);

      vec3 plastic = vec3(0.04, 0.043, 0.05) * (0.55 + 0.9 * diff) + vec3(0.38) * spec + vec3(0.07) * fres;
      vec3 sc = col * (0.58 + 0.5 * diff) + vec3(0.16) * spec;
      if (uLabel >= 0.0 && dot(fdir, uLabelDir) > 0.5) {
        vec3 rel = vWorld - uCenter;
        vec2 st = vec2(dot(rel, uLabelRight) / 0.6 + 0.5, 0.5 - dot(rel, uLabelUp) / 0.6);
        if (st.x > 0.0 && st.x < 1.0 && st.y > 0.0 && st.y < 1.0) {
          float la = texture2D(uAtlas, vec2((st.x + uLabel) / 9.0, st.y)).a;
          float lum = dot(col, vec3(0.299, 0.587, 0.114));
          sc = mix(sc, lum > 0.45 ? vec3(0.1) : vec3(0.95), la * uLabelMix);
        }
      }
      float g = dot(sc, vec3(0.299, 0.587, 0.114));
      sc = mix(sc, vec3(g) * 0.42 + 0.07, uDim);
      plastic = mix(plastic, plastic * 0.8, uDim);
      // pieces being solved right now: the edges around the stickers light up (a thin dark ring stays next to the sticker)
      plastic = mix(plastic, vec3(0.93, 0.95, 1.0) * (0.72 + 0.28 * diff), uGlow * smoothstep(0.014, 0.03, d));
      if (uArrow > 0.5) {
        // move direction arrow on the layer's side stickers: it points where the sticker will go during the move
        vec3 wn = uRot * fdir;
        if (abs(dot(wn, uArrowAxis)) < 0.5) {
          vec3 adir = cross(uArrowAxis, wn);
          vec3 rel = vWorld - uRot * uOffset;
          float au = dot(rel, adir);
          float aw = abs(dot(rel, uArrowAxis));
          float shaft = max(abs(au + 0.08) - 0.16, aw - 0.05);
          float head = max(0.06 - au, aw - (0.27 - au) * 0.8);
          float al = 1.0 - smoothstep(-0.008, 0.008, min(shaft, head));
          float alum = dot(col, vec3(0.299, 0.587, 0.114));
          sc = mix(sc, alum > 0.45 ? vec3(0.05) : vec3(1.0), al * 0.92);
        }
      }
      gl_FragColor = vec4(mix(plastic, sc, mask), 1.0);
    }`;

  function roundedBox() {
    const a = HALF - BEVEL;
    const t15 = Math.tan(Math.PI / 12);
    const t30 = Math.tan(Math.PI / 6);
    const s = [-HALF, -(a + BEVEL * t30), -(a + BEVEL * t15), -a, a, a + BEVEL * t15, a + BEVEL * t30, HALF];
    const pos = [];
    const nrm = [];
    const idx = [];
    const clamp = (x) => Math.max(-a, Math.min(a, x));
    for (let d = 0; d < 3; d++) {
      const u = (d + 1) % 3;
      const v = (d + 2) % 3;
      for (const sign of [-1, 1]) {
        const base = pos.length / 3;
        for (let j = 0; j < s.length; j++) {
          for (let i = 0; i < s.length; i++) {
            const p = [0, 0, 0];
            p[d] = sign * HALF;
            p[u] = s[i];
            p[v] = s[j];
            const q = p.map(clamp);
            const n = [p[0] - q[0], p[1] - q[1], p[2] - q[2]];
            const len = Math.hypot(n[0], n[1], n[2]);
            n[0] /= len; n[1] /= len; n[2] /= len;
            pos.push(q[0] + BEVEL * n[0], q[1] + BEVEL * n[1], q[2] + BEVEL * n[2]);
            nrm.push(n[0], n[1], n[2]);
          }
        }
        const w = s.length;
        for (let j = 0; j < w - 1; j++) {
          for (let i = 0; i < w - 1; i++) {
            const k = base + j * w + i;
            idx.push(k, k + 1, k + w, k + 1, k + w + 1, k + w);
          }
        }
      }
    }
    return { pos: new Float32Array(pos), nrm: new Float32Array(nrm), idx: new Uint16Array(idx) };
  }

  function perspective(fovy, aspect, near, far) {
    const f = 1 / Math.tan(fovy / 2);
    const m = new Float32Array(16);
    m[0] = f / aspect; m[5] = f; m[10] = (far + near) / (near - far); m[11] = -1; m[14] = (2 * far * near) / (near - far);
    return m;
  }
  function lookAt(eye, up) {
    const z = norm(eye);
    const x = norm(cross(up, z));
    const y = cross(z, x);
    const m = new Float32Array(16);
    m[0] = x[0]; m[4] = x[1]; m[8] = x[2]; m[12] = -dot(x, eye);
    m[1] = y[0]; m[5] = y[1]; m[9] = y[2]; m[13] = -dot(y, eye);
    m[2] = z[0]; m[6] = z[1]; m[10] = z[2]; m[14] = -dot(z, eye);
    m[15] = 1;
    return { m, x, y, z };
  }
  function mul4(a, b) {
    const r = new Float32Array(16);
    for (let c = 0; c < 4; c++) {
      for (let rr = 0; rr < 4; rr++) {
        r[c * 4 + rr] = a[rr] * b[c * 4] + a[4 + rr] * b[c * 4 + 1] + a[8 + rr] * b[c * 4 + 2] + a[12 + rr] * b[c * 4 + 3];
      }
    }
    return r;
  }
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const norm = (a) => {
    const l = Math.hypot(a[0], a[1], a[2]) || 1;
    return [a[0] / l, a[1] / l, a[2] / l];
  };
  // rotation around the unit axis n by angle t (row-major)
  function axisAngle(n, t) {
    const c = Math.cos(t), s = Math.sin(t), k = 1 - c;
    const [x, y, z] = n;
    return [
      c + x * x * k, x * y * k - z * s, x * z * k + y * s,
      y * x * k + z * s, c + y * y * k, y * z * k - x * s,
      z * x * k - y * s, z * y * k + x * s, c + z * z * k,
    ];
  }
  const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);

  const DEFAULT_YAW = 0.6;
  const DEFAULT_PITCH = 0.48;

  class CubeView {
    constructor(canvas) {
      this.canvas = canvas;
      const gl = canvas.getContext('webgl', { antialias: true, alpha: true });
      if (!gl) throw new Error('WebGL is not available');
      this.gl = gl;
      const deriv = !!gl.getExtension('OES_standard_derivatives');
      const prog = gl.createProgram();
      for (const [type, src] of [[gl.VERTEX_SHADER, VS], [gl.FRAGMENT_SHADER, FS(deriv)]]) {
        const sh = gl.createShader(type);
        gl.shaderSource(sh, src);
        gl.compileShader(sh);
        if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(sh));
        gl.attachShader(prog, sh);
      }
      gl.linkProgram(prog);
      if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(prog));
      gl.useProgram(prog);
      this.loc = {};
      for (const n of ['uViewProj', 'uRot', 'uOffset', 'uColors', 'uDim', 'uGlow', 'uEye', 'uLight', 'uAtlas', 'uLabel', 'uCenter', 'uLabelRight', 'uLabelUp', 'uLabelDir', 'uLabelMix', 'uArrow', 'uArrowAxis']) this.loc[n] = gl.getUniformLocation(prog, n);
      const mesh = roundedBox();
      this.count = mesh.idx.length;
      const bind = (name, data) => {
        const buf = gl.createBuffer();
        gl.bindBuffer(gl.ARRAY_BUFFER, buf);
        gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
        const l = gl.getAttribLocation(prog, name);
        gl.enableVertexAttribArray(l);
        gl.vertexAttribPointer(l, 3, gl.FLOAT, false, 0, 0);
      };
      bind('aPos', mesh.pos);
      bind('aNormal', mesh.nrm);
      const ib = gl.createBuffer();
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ib);
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, mesh.idx, gl.STATIC_DRAW);
      gl.enable(gl.DEPTH_TEST);
      gl.clearColor(0, 0, 0, 0);

      // 9 × 96 px atlas drawn through a 2D canvas: face letters for the centers and digits 1–3 in a circle for the tracked stickers
      const atlas = document.createElement('canvas');
      atlas.width = 9 * 96;
      atlas.height = 96;
      const ax = atlas.getContext('2d');
      ax.font = '700 76px "IBM Plex Mono", Consolas, monospace';
      ax.textAlign = 'center';
      ax.textBaseline = 'middle';
      ax.fillStyle = '#fff';
      DIR_FACE.forEach((f, k) => ax.fillText(f, k * 96 + 48, 52));
      for (let d = 1; d <= 3; d++) {
        const cx = (5 + d) * 96 + 48;
        ax.globalCompositeOperation = 'source-over';
        ax.beginPath();
        ax.arc(cx, 48, 43, 0, Math.PI * 2);
        ax.fill();
        ax.globalCompositeOperation = 'destination-out';
        ax.font = '700 64px "IBM Plex Mono", Consolas, monospace';
        ax.fillText(String(d), cx, 52);
      }
      const tex = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D, tex);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, atlas);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      gl.uniform1i(this.loc.uAtlas, 0);

      // 26 cubies
      this.cubies = [];
      this.byHome = new Map();
      for (let x = -1; x <= 1; x++) {
        for (let y = -1; y <= 1; y++) {
          for (let z = -1; z <= 1; z++) {
            if (!x && !y && !z) continue;
            const home = [x, y, z];
            const colors = new Float32Array(18);
            const faces = [];
            DIRS.forEach((d, k) => {
              const on = dot(d, home) === 1;
              const col = on ? STICKER[DIR_FACE[k]] : [-1, 0, 0];
              colors.set(col, k * 3);
              if (on) faces.push({ dir: d, face: DIR_FACE[k] });
            });
            let label = null;
            if (faces.length === 1) {
              const k = DIRS.indexOf(faces[0].dir);
              label = { k, right: LABEL_RIGHT[k], up: LABEL_UP[k] };
            }
            this.byHome.set(home.join(','), this.cubies.length);
            this.cubies.push({ home, r: 0, colors, faces, label });
          }
        }
      }
      this.highlight = null; // Set of cubie indices, or null = dim nothing
      this.lit = null; // Set of further cubies kept at full brightness; when given, the highlighted ones also glow
      this.marks = null; // Map cubie index → { dir, n }: a digit on one sticker
      this.arrow = null; // the move whose direction the arrows on the layer show, or null
      this.yaw = DEFAULT_YAW;
      this.pitch = DEFAULT_PITCH;
      this.camTween = null;
      this.anim = null;
      this.dirty = true;
      this.onOrbit = null;
      this._initPointer();
      new ResizeObserver(() => this._resize()).observe(canvas);
      this._resize();
      const loop = (now) => {
        this._tick(now);
        requestAnimationFrame(loop);
      };
      requestAnimationFrame(loop);
    }

    // ---- state ----------------------------------------------------------------
    reset() {
      this.finish();
      for (const c of this.cubies) c.r = 0;
      this.dirty = true;
    }
    _layer(m) {
      const n = C.NORMALS[C.faceOf(m)];
      const out = [];
      this.cubies.forEach((c, i) => {
        if (dot(C.mvec(C.ROT[c.r], c.home), n) === 1) out.push(i);
      });
      return out;
    }
    applyMove(m) {
      const q = C.FACE_ROT[C.faceOf(m)][m % 3];
      for (const i of this._layer(m)) this.cubies[i].r = C.MUL[q * 24 + this.cubies[i].r];
      this.dirty = true;
    }
    setFromMoves(moves) {
      this.reset();
      for (const m of moves) this.applyMove(m);
    }
    // Performs a move with animation; returns a Promise that resolves when it finishes (even early, via finish()).
    animate(m, ms) {
      this.finish();
      const k = m % 3;
      const total = k === 0 ? -Math.PI / 2 : k === 1 ? -Math.PI : Math.PI / 2;
      return new Promise((resolve) => {
        this.anim = { m, n: C.NORMALS[C.faceOf(m)], set: new Set(this._layer(m)), total, ms, start: performance.now(), resolve };
        this.dirty = true;
      });
    }
    finish() {
      if (!this.anim) return;
      const a = this.anim;
      this.anim = null;
      this.applyMove(a.m);
      a.resolve();
    }
    cubieOfHome(home) {
      return this.byHome.get(home.join(','));
    }
    position(i) {
      const c = this.cubies[i];
      return C.mvec(C.ROT[c.r], c.home);
    }
    // set = the pieces to emphasize, everything else is dimmed. With lit (a Set of further cubies, possibly empty) there
    // are three levels: dimmed, lit (normal brightness) and the pieces in set, which get glowing edges on top of that.
    setHighlight(set, lit) {
      this.highlight = set && set.size ? set : null;
      this.lit = this.highlight && lit ? lit : null;
      this.dirty = true;
    }
    _dimmed(i) {
      return !!this.highlight && !this.highlight.has(i) && !(this.lit && this.lit.has(i));
    }
    _glowing(i) {
      return !!this.lit && this.highlight.has(i);
    }
    // Numbers the stickers: a list of { home, dir, n } (the piece's home position, the sticker's home direction, digit 1–3), or null.
    setMarks(list) {
      this.marks = null;
      if (list && list.length) {
        this.marks = new Map();
        for (const mk of list) this.marks.set(this.cubieOfHome(mk.home), { dir: mk.dir, n: mk.n });
      }
      this.dirty = true;
    }
    // Direction arrows: on the layer's side stickers they show which way move m turns the layer (null = hide).
    setArrow(m) {
      this.arrow = m === null || m === undefined ? null : m;
      this.dirty = true;
    }
    // the axis chosen so that a sticker with normal n travels in the direction cross(axis, n) during the move
    _arrowAxis() {
      const s = this.arrow % 3 === 2 ? 1 : -1;
      return C.NORMALS[C.faceOf(this.arrow)].map((v) => v * s);
    }
    // Sticker colors by face (for the 2D net): { U: [9 × {color, hl, cur, mark, light, arrow}], ... }
    facelets() {
      const arrowSet = this.arrow !== null ? new Set(this._layer(this.arrow)) : null;
      const axis = arrowSet ? this._arrowAxis() : null;
      const out = {};
      for (const f of DIR_FACE) out[f] = new Array(9);
      this.cubies.forEach((c, i) => {
        const p = C.mvec(C.ROT[c.r], c.home);
        const mk = this.marks && this.marks.get(i);
        for (const fc of c.faces) {
          const n = C.mvec(C.ROT[c.r], fc.dir);
          const face = DIR_FACE[DIRS.findIndex((d) => d[0] === n[0] && d[1] === n[1] && d[2] === n[2])];
          let col, row;
          const [x, y, z] = p;
          if (face === 'F') { col = x + 1; row = 1 - y; }
          else if (face === 'R') { col = 1 - z; row = 1 - y; }
          else if (face === 'B') { col = 1 - x; row = 1 - y; }
          else if (face === 'L') { col = z + 1; row = 1 - y; }
          else if (face === 'U') { col = x + 1; row = z + 1; }
          else { col = x + 1; row = 1 - z; }
          const rgb = STICKER[fc.face];
          out[face][row * 3 + col] = {
            color: css(rgb),
            hl: !this._dimmed(i),
            cur: this._glowing(i),
            mark: mk && dot(mk.dir, fc.dir) === 1 ? mk.n : 0,
            light: rgb[0] * 0.299 + rgb[1] * 0.587 + rgb[2] * 0.114 > 0.45,
            arrow: null,
          };
          if (arrowSet && arrowSet.has(i) && dot(n, axis) === 0) {
            const d = cross(axis, n);
            out[face][row * 3 + col].arrow = [dot(d, NET_RIGHT[face]), dot(d, NET_DOWN[face])];
          }
        }
      });
      return out;
    }

    // ---- camera ---------------------------------------------------------------
    setCamera(yaw, pitch, ms) {
      let dy = yaw - this.yaw;
      dy = ((dy + Math.PI) % (2 * Math.PI) + 2 * Math.PI) % (2 * Math.PI) - Math.PI;
      if (!ms) {
        this.yaw += dy;
        this.pitch = pitch;
        this.camTween = null;
      } else {
        this.camTween = { y0: this.yaw, p0: this.pitch, y1: this.yaw + dy, p1: pitch, start: performance.now(), ms };
      }
      this.dirty = true;
    }
    resetCamera(ms) {
      this.setCamera(DEFAULT_YAW, DEFAULT_PITCH, ms);
    }
    _initPointer() {
      const cv = this.canvas;
      let drag = null;
      cv.addEventListener('pointerdown', (e) => {
        drag = { x: e.clientX, y: e.clientY };
        cv.setPointerCapture(e.pointerId);
        this.camTween = null;
      });
      cv.addEventListener('pointermove', (e) => {
        if (!drag) return;
        this.yaw -= (e.clientX - drag.x) * 0.009;
        this.pitch = Math.max(-1.35, Math.min(1.35, this.pitch + (e.clientY - drag.y) * 0.009));
        drag.x = e.clientX;
        drag.y = e.clientY;
        this.dirty = true;
        if (this.onOrbit) this.onOrbit();
      });
      const end = () => (drag = null);
      cv.addEventListener('pointerup', end);
      cv.addEventListener('pointercancel', end);
    }
    _resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(1, Math.round(this.canvas.clientWidth * dpr));
      const h = Math.max(1, Math.round(this.canvas.clientHeight * dpr));
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }
      this.dirty = true;
    }

    // ---- drawing --------------------------------------------------------------
    _tick(now) {
      if (this.camTween) {
        const t = Math.min(1, (now - this.camTween.start) / this.camTween.ms);
        const e = ease(t);
        this.yaw = this.camTween.y0 + (this.camTween.y1 - this.camTween.y0) * e;
        this.pitch = this.camTween.p0 + (this.camTween.p1 - this.camTween.p0) * e;
        if (t >= 1) this.camTween = null;
        this.dirty = true;
      }
      let animRot = null;
      if (this.anim) {
        const t = Math.min(1, (now - this.anim.start) / this.anim.ms);
        if (t >= 1) this.finish();
        else animRot = axisAngle(this.anim.n, this.anim.total * ease(t));
        this.dirty = true;
      }
      if (!this.dirty) return;
      this.dirty = false;
      this._draw(animRot);
    }
    _draw(animRot) {
      const gl = this.gl;
      const w = this.canvas.width, h = this.canvas.height;
      gl.viewport(0, 0, w, h);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      const aspect = w / h;
      const fov = 0.5;
      // distance chosen so that the cube fits even in a narrow window
      const dist = 3.1 / Math.tan(fov / 2) / Math.min(1, aspect * 0.95);
      const cp = Math.cos(this.pitch);
      const eye = [dist * cp * Math.sin(this.yaw), dist * Math.sin(this.pitch), dist * cp * Math.cos(this.yaw)];
      const view = lookAt(eye, [0, 1, 0]);
      const vp = mul4(perspective(fov, aspect, 1, 100), view.m);
      gl.uniformMatrix4fv(this.loc.uViewProj, false, vp);
      gl.uniform3fv(this.loc.uEye, eye);
      const light = [
        view.z[0] * 0.75 + view.y[0] * 0.75 - view.x[0] * 0.45,
        view.z[1] * 0.75 + view.y[1] * 0.75 - view.x[1] * 0.45,
        view.z[2] * 0.75 + view.y[2] * 0.75 - view.x[2] * 0.45,
      ];
      gl.uniform3fv(this.loc.uLight, light);
      const m3 = new Float32Array(9);
      // arrows only on a cube at rest; during an animation they would point at a layer that is already moving
      const arrowSet = this.arrow !== null && !this.anim ? new Set(this._layer(this.arrow)) : null;
      if (arrowSet) gl.uniform3fv(this.loc.uArrowAxis, this._arrowAxis());
      this.cubies.forEach((c, i) => {
        let r = C.ROT[c.r];
        if (animRot && this.anim && this.anim.set.has(i)) r = C.mmul(animRot, r);
        // uniformMatrix3fv wants the matrix column-major
        m3[0] = r[0]; m3[1] = r[3]; m3[2] = r[6];
        m3[3] = r[1]; m3[4] = r[4]; m3[5] = r[7];
        m3[6] = r[2]; m3[7] = r[5]; m3[8] = r[8];
        gl.uniformMatrix3fv(this.loc.uRot, false, m3);
        gl.uniform3fv(this.loc.uOffset, c.home);
        gl.uniform3fv(this.loc.uColors, c.colors);
        gl.uniform1f(this.loc.uDim, this._dimmed(i) ? 0.82 : 0);
        gl.uniform1f(this.loc.uGlow, this._glowing(i) ? 1 : 0);
        gl.uniform1f(this.loc.uArrow, arrowSet && arrowSet.has(i) ? 1 : 0);
        const mk = this.marks && this.marks.get(i);
        if (c.label) {
          gl.uniform1f(this.loc.uLabel, c.label.k);
          gl.uniform3fv(this.loc.uCenter, c.home);
          gl.uniform3fv(this.loc.uLabelRight, c.label.right);
          gl.uniform3fv(this.loc.uLabelUp, c.label.up);
          gl.uniform3fv(this.loc.uLabelDir, DIRS[c.label.k]);
          gl.uniform1f(this.loc.uLabelMix, 0.62);
        } else if (mk) {
          // the digit stands upright relative to the face the sticker currently points at, and during an animation it turns with the layer
          const nw = C.mvec(C.ROT[c.r], mk.dir);
          const k = DIRS.findIndex((d) => d[0] === nw[0] && d[1] === nw[1] && d[2] === nw[2]);
          let right = LABEL_RIGHT[k];
          let up = LABEL_UP[k];
          let center = C.mvec(C.ROT[c.r], c.home);
          if (animRot && this.anim && this.anim.set.has(i)) {
            right = C.mvec(animRot, right);
            up = C.mvec(animRot, up);
            center = C.mvec(animRot, center);
          }
          gl.uniform1f(this.loc.uLabel, 5 + mk.n);
          gl.uniform3fv(this.loc.uCenter, center);
          gl.uniform3fv(this.loc.uLabelRight, right);
          gl.uniform3fv(this.loc.uLabelUp, up);
          gl.uniform3fv(this.loc.uLabelDir, mk.dir);
          gl.uniform1f(this.loc.uLabelMix, 0.9);
        } else {
          gl.uniform1f(this.loc.uLabel, -1);
        }
        gl.drawElements(gl.TRIANGLES, this.count, gl.UNSIGNED_SHORT, 0);
      });
    }
  }

  root.CubeView = CubeView;
  root.CubeView.STICKER_CSS = Object.fromEntries(Object.entries(STICKER).map(([k, v]) => [k, css(v)]));
})(window);
