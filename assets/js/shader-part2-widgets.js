/* Interactive GLSL / WebGL2 & Smoothstep Widgets for Shader Randomness: Part 2 */
(() => {
  const f32 = Math.fround;

  // -------------------------------------------------------------------------
  // Shared UI Helpers: Checkbox Chips & Draggable Split-Pane Curtains
  // -------------------------------------------------------------------------
  function bindToggleChip(chkId, chipId, onChange) {
    const chk = document.getElementById(chkId);
    const chip = document.getElementById(chipId);
    if (!chk || !chip) return;
    const sync = () => {
      chip.classList.toggle("is-on", chk.checked);
    };
    chk.addEventListener("change", () => {
      sync();
      onChange(chk.checked);
    });
    sync();
  }

  function bindSplitPane({ wrapId, dividerId, badgeLId, badgeRId, initialSplit, onSplit }) {
    const wrap = document.getElementById(wrapId);
    const divider = document.getElementById(dividerId);
    const badgeL = document.getElementById(badgeLId);
    const badgeR = document.getElementById(badgeRId);
    if (!wrap || !divider) return;

    let split = initialSplit;
    let dragging = false;

    function syncSplitUI() {
      const pct = (split * 100).toFixed(2);
      divider.style.left = pct + "%";
      divider.setAttribute("aria-valuenow", String(Math.round(split * 100)));

      const w = wrap.clientWidth || 640;
      if (badgeL) {
        const minL = (badgeL.offsetWidth || 104) + 22;
        badgeL.style.opacity = split * w < minL ? "0" : "1";
      }
      if (badgeR) {
        const minR = (badgeR.offsetWidth || 104) + 22;
        badgeR.style.opacity = (1 - split) * w < minR ? "0" : "1";
      }
    }

    function setSplit(val) {
      split = Math.max(0.0, Math.min(1.0, val));
      syncSplitUI();
      onSplit(split);
    }

    function pointerToSplit(clientX) {
      const rect = wrap.getBoundingClientRect();
      if (rect.width <= 0) return split;
      return (clientX - rect.left) / rect.width;
    }

    wrap.addEventListener("pointerdown", e => {
      if (e.button !== undefined && e.button !== 0) return;
      const rect = wrap.getBoundingClientRect();
      if (rect.width <= 0) return;

      // On touch devices, only capture when grabbing near the divider handle so vertical scrolling stays natural
      if (e.pointerType === "touch") {
        const divX = rect.left + split * rect.width;
        const nearHandle = e.target === divider || divider.contains(e.target) || Math.abs(e.clientX - divX) <= 28;
        if (!nearHandle) return;
      }

      dragging = true;
      wrap.setPointerCapture(e.pointerId);
      setSplit(pointerToSplit(e.clientX));
      e.preventDefault();
    });

    wrap.addEventListener("pointermove", e => {
      if (!dragging) return;
      setSplit(pointerToSplit(e.clientX));
    });

    const stopDrag = () => { dragging = false; };
    wrap.addEventListener("pointerup", stopDrag);
    wrap.addEventListener("pointercancel", stopDrag);

    divider.addEventListener("keydown", e => {
      const step = e.shiftKey ? 0.10 : 0.04;
      if (e.key === "ArrowLeft") {
        setSplit(split - step);
        e.preventDefault();
      } else if (e.key === "ArrowRight") {
        setSplit(split + step);
        e.preventDefault();
      } else if (e.key === "Home") {
        setSplit(0.0);
        e.preventDefault();
      } else if (e.key === "End") {
        setSplit(1.0);
        e.preventDefault();
      }
    });

    window.addEventListener("resize", syncSplitUI, { passive: true });
    requestAnimationFrame(syncSplitUI);
  }

  // -------------------------------------------------------------------------
  // 1. Exact IEEE-754 float32 1D Barcode Renderer (matches GPU float32 bit-for-bit)
  // -------------------------------------------------------------------------
  function drawBarcode1D(canvas, alpha) {
    if (!canvas) return { nonZero: 0, white: 0 };
    const W = 1280;
    const H = canvas.height || 180;
    if (canvas.width !== W) canvas.width = W;
    const ctx = canvas.getContext("2d");
    const img = ctx.createImageData(W, H);
    const data = img.data;

    const af = f32(alpha);
    const colVal = new Uint8Array(W);
    let nonZero = 0;
    let white = 0;

    for (let x = 0; x < W; x++) {
      const sf = f32(Math.sin(f32(x)));
      const pf = f32(af * sf);
      const fr = pf - Math.floor(pf);
      if (fr > 0.0) nonZero++;
      if (fr >= 0.5) {
        white++;
        colVal[x] = 255;
      } else {
        colVal[x] = 0;
      }
    }

    // Fill first scanline, then copy across all H rows via Uint32Array view (< 0.2 ms)
    const u32 = new Uint32Array(data.buffer);
    for (let x = 0; x < W; x++) {
      const v = colVal[x];
      u32[x] = (255 << 24) | (v << 16) | (v << 8) | v;
    }
    for (let y = 1; y < H; y++) {
      u32.copyWithin(y * W, 0, W);
    }
    ctx.putImageData(img, 0, 0);
    return { nonZero, white };
  }

  // Static-param live strips for alpha = 10^3 and alpha = 10^6
  drawBarcode1D(document.getElementById("p2Canvas1e3"), 1e3);
  drawBarcode1D(document.getElementById("p2Canvas1e6"), 1e6);

  function tex(expr, fallback) {
    if (window.katex && typeof window.katex.renderToString === "function") {
      try {
        return window.katex.renderToString(expr, { throwOnError: false });
      } catch (_) {}
    }
    return fallback !== undefined ? fallback : expr;
  }

  const katexRefreshCallbacks = [];
  window.addEventListener("load", () => {
    katexRefreshCallbacks.forEach(fn => fn());
  });

  // Interactive 1D Float-Precision Explorer (defaults to alpha = 10^9)
  const c1e9 = document.getElementById("p2Canvas1e9");
  if (c1e9) {
    const slider = document.getElementById("p2Alpha1DRange");
    const valEl = document.getElementById("p2Alpha1DVal");
    const statEl = document.getElementById("p2Alpha1DStat");
    const pills = document.querySelectorAll("#p2Alpha1DPills .seg-btn");
    let currentAlpha1D = 1e9;

    function fmtAlpha1DTex(a) {
      if (Math.abs(a - 8388608) / 8388608 < 0.01) return ["2^{23}\\;(8.39\\text{M})", "2^23 (8.39M)"];
      const exp = Math.log10(a);
      if (Math.abs(exp - Math.round(exp)) < 0.015) {
        const k = Math.round(exp);
        return [`10^{${k}}`, `10^${k}`];
      }
      const s = a.toExponential(2);
      const parts = s.split("e+");
      if (parts.length === 2) return [`${parts[0]} \\times 10^{${parseInt(parts[1], 10)}}`, s];
      return [s, s];
    }

    function update1D(alpha) {
      currentAlpha1D = alpha;
      const [aTex, aFb] = fmtAlpha1DTex(alpha);
      valEl.innerHTML = tex(aTex, aFb);
      const { nonZero, white } = drawBarcode1D(c1e9, alpha);
      const pctNz = ((100 * nonZero) / 1280).toFixed(1);
      const pctW = ((100 * white) / 1280).toFixed(1);
      statEl.innerHTML =
        `non-integer ${tex("\\operatorname{fract}(\\alpha \\sin x)", "fract(α sin x)")}: ${nonZero} / 1280 cols (${pctNz}%) | ` +
        `white (${tex("\\ge 0.5", "≥ 0.5")}): ${white} / 1280 (${pctW}%)`;
    }
    katexRefreshCallbacks.push(() => update1D(currentAlpha1D));

    function syncPills1D(alpha) {
      pills.forEach(btn => {
        const target = parseFloat(btn.getAttribute("data-alpha"));
        btn.classList.toggle("active", Math.abs(Math.log10(alpha) - Math.log10(target)) < 0.02);
      });
    }

    slider.addEventListener("input", () => {
      const alpha = Math.pow(10, parseFloat(slider.value));
      syncPills1D(alpha);
      update1D(alpha);
    });

    pills.forEach(btn => {
      btn.addEventListener("click", () => {
        const alpha = parseFloat(btn.getAttribute("data-alpha"));
        slider.value = Math.log10(alpha).toFixed(4);
        syncPills1D(alpha);
        update1D(alpha);
      });
    });

    update1D(1e9);
  }

  // -------------------------------------------------------------------------
  // 2. Shared Offscreen WebGL2 (#version 300 es) Engine + JS Float32 Fallback
  // -------------------------------------------------------------------------
  function createShaderEngine() {
    const glCanvas = document.createElement("canvas");
    glCanvas.width = 960;
    glCanvas.height = 540;
    const gl = glCanvas.getContext("webgl2", { antialias: false, preserveDrawingBuffer: true });

    if (gl) {
      const vsSrc = `#version 300 es
        in vec2 a_pos;
        void main() {
          gl_Position = vec4(a_pos, 0.0, 1.0);
        }`;

      const fsSrc = `#version 300 es
        precision highp float;
        precision highp int;

        uniform vec2 u_res;
        uniform int u_mode;
        uniform float u_alpha;
        uniform float u_scale;
        uniform float u_A;
        uniform float u_B;
        uniform int u_interp;
        uniform int u_zoom;
        uniform float u_split;

        out vec4 outColor;

        float rand1(float n, float alpha) {
          return fract(alpha * sin(n));
        }

        float cantorPair(float x, float y) {
          return 0.5 * (x + y) * (x + y + 1.0) + y;
        }

        uint bitInterleave(uint M, uint N) {
          M = (M | (M << 8u)) & 0x00FF00FFu;
          M = (M | (M << 4u)) & 0x0F0F0F0Fu;
          M = (M | (M << 2u)) & 0x33333333u;
          M = (M | (M << 1u)) & 0x55555555u;
          N = (N | (N << 8u)) & 0x00FF00FFu;
          N = (N | (N << 4u)) & 0x0F0F0F0Fu;
          N = (N | (N << 2u)) & 0x33333333u;
          N = (N | (N << 1u)) & 0x55555555u;
          return M | (N << 1u);
        }

        float randInterleave(vec2 p, float alpha) {
          uvec2 u = uvec2(max(p, vec2(0.0)));
          return rand1(float(bitInterleave(u.x, u.y)), alpha);
        }

        float evalValueNoise(vec2 uv, float scale, float alpha, int useSmooth) {
          vec2 st = scale * uv;
          vec2 i = floor(st);
          vec2 f = fract(st);
          vec2 cbc = (useSmooth == 1) ? (f * f * (3.0 - 2.0 * f)) : f;
          float r00 = randInterleave(i, alpha);
          float r10 = randInterleave(i + vec2(1.0, 0.0), alpha);
          float r01 = randInterleave(i + vec2(0.0, 1.0), alpha);
          float r11 = randInterleave(i + vec2(1.0, 1.0), alpha);
          return r00 + (r10 - r00) * cbc.x + (r01 - r00) * cbc.y + (r11 - r10 - r01 + r00) * cbc.x * cbc.y;
        }

        vec2 gradAt(vec2 p, float alpha) {
          float gx = -1.0 + 2.0 * rand1(cantorPair(p.x, p.y), alpha);
          float gy = -1.0 + 2.0 * randInterleave(p, alpha);
          return vec2(gx, gy);
        }

        float evalGradNoise(vec2 uv, float scale, float alpha) {
          vec2 st = scale * uv;
          vec2 i = floor(st);
          vec2 f = fract(st);
          vec2 u = f * f * (3.0 - 2.0 * f);
          float d00 = dot(gradAt(i + vec2(0.0, 0.0), alpha), f - vec2(0.0, 0.0));
          float d10 = dot(gradAt(i + vec2(1.0, 0.0), alpha), f - vec2(1.0, 0.0));
          float d01 = dot(gradAt(i + vec2(0.0, 1.0), alpha), f - vec2(0.0, 1.0));
          float d11 = dot(gradAt(i + vec2(1.0, 1.0), alpha), f - vec2(1.0, 1.0));
          float nx0 = mix(d00, d10, u.x);
          float nx1 = mix(d01, d11, u.x);
          return clamp(0.5 + 0.5 * mix(nx0, nx1, u.y), 0.0, 1.0);
        }

        void main() {
          vec2 rawUv = gl_FragCoord.xy / u_res;
          vec2 uv = rawUv;

          if (u_mode == 1 && u_zoom == 1) {
            // 2.5x center zoom to inspect tilted wave crests
            uv = 0.3 + 0.4 * rawUv;
          } else if (u_mode == 2 && u_zoom == 1) {
            // Upper-right corner zoom [0.55, 1.0]^2 to inspect antidiagonal banding
            uv = 0.55 + 0.45 * rawUv;
          }

          float val = 0.0;
          if (u_mode == 1) {
            vec2 xy = floor(u_scale * uv);
            val = rand1(u_A * xy.x + u_B * xy.y, u_alpha);
          } else if (u_mode == 2) {
            vec2 xy = floor(u_scale * uv);
            val = rand1(cantorPair(xy.x, xy.y), u_alpha);
          } else if (u_mode == 3) {
            vec2 xy = floor(u_scale * uv);
            val = randInterleave(xy, u_alpha);
          } else if (u_mode == 4) {
            val = evalValueNoise(uv, u_scale, u_alpha, u_interp);
          } else if (u_mode == 5) {
            if (rawUv.x < u_split) {
              val = evalValueNoise(uv, u_scale, u_alpha, 1);
            } else {
              val = randInterleave(floor(u_scale * uv), u_alpha);
            }
          } else if (u_mode == 6) {
            if (rawUv.x < u_split) {
              val = evalGradNoise(uv, u_scale, u_alpha);
            } else {
              val = evalValueNoise(uv, u_scale, u_alpha, 1);
            }
          }

          outColor = vec4(vec3(val), 1.0);
        }`;

      function compile(type, src) {
        const sh = gl.createShader(type);
        gl.shaderSource(sh, src);
        gl.compileShader(sh);
        if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
          gl.deleteShader(sh);
          return null;
        }
        return sh;
      }

      const vs = compile(gl.VERTEX_SHADER, vsSrc);
      const fs = compile(gl.FRAGMENT_SHADER, fsSrc);
      if (vs && fs) {
        const prog = gl.createProgram();
        gl.attachShader(prog, vs);
        gl.attachShader(prog, fs);
        gl.linkProgram(prog);
        if (gl.getProgramParameter(prog, gl.LINK_STATUS)) {
          const vao = gl.createVertexArray();
          gl.bindVertexArray(vao);
          const buf = gl.createBuffer();
          gl.bindBuffer(gl.ARRAY_BUFFER, buf);
          gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);
          const locPos = gl.getAttribLocation(prog, "a_pos");
          gl.enableVertexAttribArray(locPos);
          gl.vertexAttribPointer(locPos, 2, gl.FLOAT, false, 0, 0);

          const locs = {
            res: gl.getUniformLocation(prog, "u_res"),
            mode: gl.getUniformLocation(prog, "u_mode"),
            alpha: gl.getUniformLocation(prog, "u_alpha"),
            scale: gl.getUniformLocation(prog, "u_scale"),
            A: gl.getUniformLocation(prog, "u_A"),
            B: gl.getUniformLocation(prog, "u_B"),
            interp: gl.getUniformLocation(prog, "u_interp"),
            zoom: gl.getUniformLocation(prog, "u_zoom"),
            split: gl.getUniformLocation(prog, "u_split"),
          };

          return function renderToCanvas(targetCanvas, opts) {
            const W = targetCanvas.width;
            const H = targetCanvas.height;
            if (glCanvas.width !== W || glCanvas.height !== H) {
              glCanvas.width = W;
              glCanvas.height = H;
            }
            gl.viewport(0, 0, W, H);
            gl.useProgram(prog);
            gl.bindVertexArray(vao);
            gl.uniform2f(locs.res, W, H);
            gl.uniform1i(locs.mode, opts.mode);
            gl.uniform1f(locs.alpha, opts.alpha ?? 50000.0);
            gl.uniform1f(locs.scale, opts.scale ?? 500.0);
            gl.uniform1f(locs.A, opts.A ?? 33.718);
            gl.uniform1f(locs.B, opts.B ?? 52.112);
            gl.uniform1i(locs.interp, opts.interp ?? 1);
            gl.uniform1i(locs.zoom, opts.zoom ?? 0);
            gl.uniform1f(locs.split, opts.split ?? 2.0);
            gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);

            const ctx = targetCanvas.getContext("2d");
            ctx.drawImage(glCanvas, 0, 0);
          };
        }
      }
    }

    // Software 2D Canvas Fallback (exact float32 + uint32 math if WebGL2 is unavailable)
    function bitInterleaveJS(M, N) {
      M = ((M | (M << 8)) & 0x00ff00ff) >>> 0;
      M = ((M | (M << 4)) & 0x0f0f0f0f) >>> 0;
      M = ((M | (M << 2)) & 0x33333333) >>> 0;
      M = ((M | (M << 1)) & 0x55555555) >>> 0;
      N = ((N | (N << 8)) & 0x00ff00ff) >>> 0;
      N = ((N | (N << 4)) & 0x0f0f0f0f) >>> 0;
      N = ((N | (N << 2)) & 0x33333333) >>> 0;
      N = ((N | (N << 1)) & 0x55555555) >>> 0;
      return (M | ((N << 1) >>> 0)) >>> 0;
    }

    function rand1JS(n, af) {
      const pf = f32(af * f32(Math.sin(f32(n))));
      return pf - Math.floor(pf);
    }

    function cantorJS(x, y) {
      const s = f32(x + y);
      return f32(f32(0.5 * f32(s * f32(s + 1.0))) + y);
    }

    function randInterJS(ix, iy, af) {
      const idx = bitInterleaveJS(ix < 0 ? 0 : ix | 0, iy < 0 ? 0 : iy | 0);
      return rand1JS(idx, af);
    }

    return function renderFallback(targetCanvas, opts) {
      const W = 480, H = 270;
      if (targetCanvas.width !== W || targetCanvas.height !== H) {
        targetCanvas.width = W;
        targetCanvas.height = H;
      }
      const ctx = targetCanvas.getContext("2d");
      const img = ctx.createImageData(W, H);
      const u32 = new Uint32Array(img.data.buffer);
      const af = f32(opts.alpha ?? 50000.0);
      const scale = opts.scale ?? 500.0;
      const A = f32(opts.A ?? 33.718);
      const B = f32(opts.B ?? 52.112);
      const interp = opts.interp ?? 1;
      const zoom = opts.zoom ?? 0;
      const split = opts.split ?? 2.0;

      for (let py = 0; py < H; py++) {
        // Flip Y to match OpenGL bottom-left origin
        const rawV = (H - 1 - py + 0.5) / H;
        for (let px = 0; px < W; px++) {
          const rawU = (px + 0.5) / W;
          let u = rawU, v = rawV;
          if (opts.mode === 1 && zoom === 1) { u = 0.3 + 0.4 * rawU; v = 0.3 + 0.4 * rawV; }
          else if (opts.mode === 2 && zoom === 1) { u = 0.55 + 0.45 * rawU; v = 0.55 + 0.45 * rawV; }

          let val = 0.0;
          if (opts.mode === 1) {
            const x = Math.floor(scale * u), y = Math.floor(scale * v);
            val = rand1JS(f32(f32(A * x) + f32(B * y)), af);
          } else if (opts.mode === 2) {
            const x = Math.floor(scale * u), y = Math.floor(scale * v);
            val = rand1JS(cantorJS(x, y), af);
          } else if (opts.mode === 3) {
            val = randInterJS(Math.floor(scale * u), Math.floor(scale * v), af);
          } else if (opts.mode === 4 || (opts.mode === 5 && rawU < split) || (opts.mode === 6 && rawU >= split)) {
            const sx = scale * u, sy = scale * v;
            const ix = Math.floor(sx), iy = Math.floor(sy);
            const fx = sx - ix, fy = sy - iy;
            const useSm = opts.mode === 4 ? interp === 1 : true;
            const cx = useSm ? fx * fx * (3 - 2 * fx) : fx;
            const cy = useSm ? fy * fy * (3 - 2 * fy) : fy;
            const r00 = randInterJS(ix, iy, af), r10 = randInterJS(ix + 1, iy, af);
            const r01 = randInterJS(ix, iy + 1, af), r11 = randInterJS(ix + 1, iy + 1, af);
            val = r00 + (r10 - r00) * cx + (r01 - r00) * cy + (r11 - r10 - r01 + r00) * cx * cy;
          } else if (opts.mode === 5) {
            val = randInterJS(Math.floor(scale * u), Math.floor(scale * v), af);
          } else if (opts.mode === 6) {
            const sx = scale * u, sy = scale * v;
            const ix = Math.floor(sx), iy = Math.floor(sy);
            const fx = sx - ix, fy = sy - iy;
            const cx = fx * fx * (3 - 2 * fx), cy = fy * fy * (3 - 2 * fy);
            const g = (gx, gy, dx, dy) => {
              const vx = -1 + 2 * rand1JS(cantorJS(gx, gy), af);
              const vy = -1 + 2 * randInterJS(gx, gy, af);
              return vx * dx + vy * dy;
            };
            const d00 = g(ix, iy, fx, fy), d10 = g(ix + 1, iy, fx - 1, fy);
            const d01 = g(ix, iy + 1, fx, fy - 1), d11 = g(ix + 1, iy + 1, fx - 1, fy - 1);
            const nx0 = d00 + (d10 - d00) * cx, nx1 = d01 + (d11 - d01) * cx;
            val = Math.min(1, Math.max(0, 0.5 + 0.5 * (nx0 + (nx1 - nx0) * cy)));
          }
          const c = Math.max(0, Math.min(255, (val * 255) | 0));
          u32[py * W + px] = (255 << 24) | (c << 16) | (c << 8) | c;
        }
      }
      ctx.putImageData(img, 0, 0);
    };
  }

  const renderShader = createShaderEngine();

  // -------------------------------------------------------------------------
  // 3. Wire Up 2D Linear Map Explorer (#p2CanvasLinear, fig04 replacement)
  // -------------------------------------------------------------------------
  const cLin = document.getElementById("p2CanvasLinear");
  if (cLin) {
    let st = { mode: 1, alpha: 50000.0, scale: 500.0, A: 33.718, B: 52.112, zoom: 0 };
    const rScale = document.getElementById("p2LinScale");
    const rA = document.getElementById("p2LinA");
    const rB = document.getElementById("p2LinB");
    const vScale = document.getElementById("p2LinScaleVal");
    const vA = document.getElementById("p2LinAVal");
    const vB = document.getElementById("p2LinBVal");
    const presets = document.querySelectorAll("#p2LinPresets .seg-btn");

    function drawLin() {
      vScale.textContent = Math.round(st.scale);
      vA.textContent = st.A.toFixed(2);
      vB.textContent = st.B.toFixed(2);
      renderShader(cLin, st);
    }

    rScale.addEventListener("input", () => { st.scale = parseFloat(rScale.value); drawLin(); });
    rA.addEventListener("input", () => {
      st.A = parseFloat(rA.value);
      presets.forEach(b => b.classList.remove("active"));
      drawLin();
    });
    rB.addEventListener("input", () => {
      st.B = parseFloat(rB.value);
      presets.forEach(b => b.classList.remove("active"));
      drawLin();
    });

    presets.forEach(btn => {
      btn.addEventListener("click", () => {
        st.A = parseFloat(btn.getAttribute("data-a"));
        st.B = parseFloat(btn.getAttribute("data-b"));
        st.alpha = parseFloat(btn.getAttribute("data-alpha"));
        rA.value = st.A;
        rB.value = st.B;
        presets.forEach(b => b.classList.toggle("active", b === btn));
        drawLin();
      });
    });

    bindToggleChip("p2LinZoomChk", "p2LinZoomChip", checked => {
      st.zoom = checked ? 1 : 0;
      drawLin();
    });

    drawLin();
  }

  // -------------------------------------------------------------------------
  // 4. Wire Up Cantor Pairing Explorer (#p2CanvasCantor, fig05 replacement)
  // -------------------------------------------------------------------------
  const cCan = document.getElementById("p2CanvasCantor");
  if (cCan) {
    let st = { mode: 2, alpha: 50000.0, scale: 500.0, zoom: 0 };
    const rScale = document.getElementById("p2CanScale");
    const vScale = document.getElementById("p2CanScaleVal");

    function drawCan() {
      vScale.textContent = Math.round(st.scale);
      renderShader(cCan, st);
    }

    rScale.addEventListener("input", () => { st.scale = parseFloat(rScale.value); drawCan(); });
    bindToggleChip("p2CanZoomChk", "p2CanZoomChip", checked => {
      st.zoom = checked ? 1 : 0;
      drawCan();
    });

    drawCan();
  }

  // -------------------------------------------------------------------------
  // 5. Wire Up Bit Interleaving & 2D Method Comparator (#p2CanvasBit, fig06)
  // -------------------------------------------------------------------------
  const cBit = document.getElementById("p2CanvasBit");
  if (cBit) {
    let st = { mode: 3, alpha: 50000.0, scale: 500.0, A: 33.718, B: 52.112, zoom: 0 };
    const rScale = document.getElementById("p2BitScale");
    const vScale = document.getElementById("p2BitScaleVal");
    const modePills = document.querySelectorAll("#p2BitModePills .seg-btn");

    function drawBit() {
      vScale.textContent = Math.round(st.scale);
      renderShader(cBit, st);
    }

    rScale.addEventListener("input", () => { st.scale = parseFloat(rScale.value); drawBit(); });
    modePills.forEach(btn => {
      btn.addEventListener("click", () => {
        st.mode = parseInt(btn.getAttribute("data-mode"), 10);
        modePills.forEach(b => b.classList.toggle("active", b === btn));
        drawBit();
      });
    });

    drawBit();
  }

  // -------------------------------------------------------------------------
  // 6. Interactive Hermite Smoothstep & 1D Lattice Patching SVG (#p2HermiteSvg)
  // -------------------------------------------------------------------------
  const hSvg = document.getElementById("p2HermiteSvg");
  if (hSvg) {
    let curveKind = "cubic"; // "cubic" | "linear" | "quintic"
    let rVals = [0.22, 0.82, 0.30, 0.74];
    let seedCount = 1;

    const kindPills = document.querySelectorAll("#p2HermitePills .seg-btn");
    const rerollBtn = document.getElementById("p2HermiteReroll");

    function morph(t, kind) {
      if (kind === "linear") return t;
      if (kind === "quintic") return t * t * t * (t * (t * 6 - 15) + 10);
      return t * t * (3 - 2 * t);
    }

    const formulaEl = document.getElementById("p2HermiteFormula");
    const LX0 = 42, LX1 = 262, RX0 = 338, RX1 = 656, YT = 12, YB = 182;
    const lxOf = t => LX0 + t * (LX1 - LX0);
    const rxOf = x => RX0 + (x / 3.0) * (RX1 - RX0);
    const yOf = v => YB - v * (YB - YT);

    function renderHermiteFormula() {
      if (!formulaEl) return;
      const [expr, fb] =
        curveKind === "linear" ? ["h(t) = t", "h(t) = t"] :
        curveKind === "quintic" ? ["h(t) = t^3(6t^2 - 15t + 10)", "h(t) = t^3(6t^2 - 15t + 10)"] :
        ["h(t) = t^2(3 - 2t)", "h(t) = t^2(3 - 2t)"];
      formulaEl.innerHTML = `Basis: ${tex(expr, fb)}`;
    }
    katexRefreshCallbacks.push(renderHermiteFormula);

    function drawHermite() {
      renderHermiteFormula();
      let out = "";

      // Horizontal gridlines for both panels
      [0.0, 0.5, 1.0].forEach(yv => {
        const y = yOf(yv).toFixed(1);
        const stroke = yv === 0.0 ? "var(--svg-axis)" : "var(--svg-grid)";
        out += `<line x1="${LX0}" y1="${y}" x2="${LX1}" y2="${y}" stroke="${stroke}" stroke-width="1"/>`;
        out += `<line x1="${RX0}" y1="${y}" x2="${RX1}" y2="${y}" stroke="${stroke}" stroke-width="1"/>`;
        out += `<text x="${LX0 - 7}" y="${(parseFloat(y) + 3.5).toFixed(1)}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="end">${yv.toFixed(1)}</text>`;
        out += `<text x="${RX0 - 7}" y="${(parseFloat(y) + 3.5).toFixed(1)}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="end">${yv.toFixed(1)}</text>`;
      });

      // Left panel vertical ticks & linear diagonal reference
      [0.0, 0.5, 1.0].forEach(tv => {
        const x = lxOf(tv).toFixed(1);
        out += `<line x1="${x}" y1="${YT}" x2="${x}" y2="${YB}" stroke="var(--svg-grid)" stroke-width="1"/>`;
        out += `<text x="${x}" y="${YB + 15}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="middle">${tv.toFixed(1)}</text>`;
      });
      out += `<text x="${0.5 * (LX0 + LX1)}" y="${YB + 29}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="middle">local coordinate t</text>`;

      // Dashed identity line on left panel
      out += `<line x1="${lxOf(0)}" y1="${yOf(0)}" x2="${lxOf(1)}" y2="${yOf(1)}" stroke="var(--svg-muted)" stroke-opacity="0.65" stroke-width="1.2" stroke-dasharray="4 3"/>`;

      // Zero-derivative horizontal tangent guides at t = 0 and t = 1 when smooth
      if (curveKind !== "linear") {
        out += `<line x1="${lxOf(0)}" y1="${yOf(0)}" x2="${lxOf(0.24)}" y2="${yOf(0)}" stroke="var(--svg-curve)" stroke-width="1.5" stroke-dasharray="2 2"/>`;
        out += `<line x1="${lxOf(0.76)}" y1="${yOf(1)}" x2="${lxOf(1)}" y2="${yOf(1)}" stroke="var(--svg-curve)" stroke-width="1.5" stroke-dasharray="2 2"/>`;
      }

      // Active basis curve on left panel
      const bPts = [];
      for (let s = 0; s <= 80; s++) {
        const t = s / 80;
        bPts.push(`${lxOf(t).toFixed(1)},${yOf(morph(t, curveKind)).toFixed(1)}`);
      }
      out += `<path d="M ${bPts.join(" L ")}" fill="none" stroke="var(--accent)" stroke-width="2.2"/>`;
      // Inflection midpoint dot
      out += `<circle cx="${lxOf(0.5).toFixed(1)}" cy="${yOf(0.5).toFixed(1)}" r="3.2" fill="var(--accent)"/>`;

      // Right panel cell boundaries x = 0, 1, 2, 3
      for (let k = 0; k <= 3; k++) {
        const x = rxOf(k).toFixed(1);
        out += `<line x1="${x}" y1="${YT}" x2="${x}" y2="${YB}" stroke="var(--svg-axis)" stroke-opacity="0.5" stroke-width="1" stroke-dasharray="3 3"/>`;
        out += `<text x="${x}" y="${YB + 15}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="middle">${k}</text>`;
      }
      out += `<text x="${0.5 * (RX0 + RX1)}" y="${YB + 29}" fill="var(--svg-muted)" font-family="monospace" font-size="9.5" text-anchor="middle">lattice coordinate x</text>`;

      // Dashed piecewise-linear reference across the 3 cells
      const linPts = rVals.map((rv, k) => `${rxOf(k).toFixed(1)},${yOf(rv).toFixed(1)}`);
      out += `<path d="M ${linPts.join(" L ")}" fill="none" stroke="var(--svg-muted)" stroke-opacity="0.65" stroke-width="1.3" stroke-dasharray="4 3"/>`;

      // Active patched curve across [0, 3]
      const pPts = [];
      for (let cell = 0; cell < 3; cell++) {
        const r0 = rVals[cell], r1 = rVals[cell + 1];
        const steps = 48;
        for (let s = 0; s <= steps; s++) {
          if (cell > 0 && s === 0) continue;
          const t = s / steps;
          const v = r0 + (r1 - r0) * morph(t, curveKind);
          pPts.push(`${rxOf(cell + t).toFixed(1)},${yOf(v).toFixed(1)}`);
        }
      }
      out += `<path d="M ${pPts.join(" L ")}" fill="none" stroke="var(--accent)" stroke-width="2.2"/>`;

      // Draggable lattice nodes r0..r3
      rVals.forEach((rv, k) => {
        const cx = rxOf(k).toFixed(1);
        const cy = yOf(rv).toFixed(1);
        out += `<circle class="lattice-node" data-idx="${k}" cx="${cx}" cy="${cy}" r="5.5" fill="var(--svg-node-bg)" stroke="var(--accent)" stroke-width="2.2" style="cursor:ns-resize;"/>`;
      });

      hSvg.innerHTML = out;
    }

    // Pointer dragging for the 4 lattice nodes
    let dragIdx = -1;
    function clientToValue(clientY) {
      const rect = hSvg.getBoundingClientRect();
      const svgY = ((clientY - rect.top) / rect.height) * 232;
      const v = (YB - svgY) / (YB - YT);
      return Math.max(0.06, Math.min(0.94, v));
    }

    hSvg.addEventListener("pointerdown", e => {
      const target = e.target;
      if (target && target.classList && target.classList.contains("lattice-node")) {
        dragIdx = parseInt(target.getAttribute("data-idx"), 10);
        hSvg.setPointerCapture(e.pointerId);
        e.preventDefault();
      }
    });
    hSvg.addEventListener("pointermove", e => {
      if (dragIdx < 0) return;
      rVals[dragIdx] = clientToValue(e.clientY);
      drawHermite();
    });
    hSvg.addEventListener("pointerup", () => { dragIdx = -1; });
    hSvg.addEventListener("pointercancel", () => { dragIdx = -1; });

    kindPills.forEach(btn => {
      btn.addEventListener("click", () => {
        curveKind = btn.getAttribute("data-kind");
        kindPills.forEach(b => b.classList.toggle("active", b === btn));
        drawHermite();
      });
    });

    if (rerollBtn) {
      rerollBtn.addEventListener("click", () => {
        seedCount += 1;
        for (let k = 0; k < 4; k++) {
          const raw = Math.sin((seedCount * 17 + k * 31) * 12.9898) * 43758.5453;
          const fr = raw - Math.floor(raw);
          rVals[k] = 0.1 + 0.8 * fr;
        }
        drawHermite();
      });
    }

    drawHermite();
  }

  // -------------------------------------------------------------------------
  // 7. Value Noise Explorer (#p2CanvasVal10, fig08) & Scale=300 Split (#p2CanvasVal300, fig09)
  // -------------------------------------------------------------------------
  const cVal10 = document.getElementById("p2CanvasVal10");
  if (cVal10) {
    let st = { mode: 4, alpha: 50000.0, scale: 10.0, interp: 1, showGrid: false };
    const rScale = document.getElementById("p2ValScale");
    const vScale = document.getElementById("p2ValScaleVal");
    const interpPills = document.querySelectorAll("#p2ValInterpPills .seg-btn");

    function drawVal10() {
      vScale.textContent = Math.round(st.scale);
      renderShader(cVal10, st);
      if (st.showGrid) {
        const ctx = cVal10.getContext("2d");
        const W = cVal10.width, H = cVal10.height;
        const n = Math.round(st.scale);
        const stride = Math.max(1, Math.ceil(n / 36));
        const scaleRatio = W / 960;

        ctx.save();
        // Pass 1: Dark contrast halo so gridlines remain legible over white lobes
        ctx.strokeStyle = "rgba(15, 23, 42, 0.54)";
        ctx.lineWidth = 2.8 * scaleRatio;
        ctx.setLineDash([]);
        for (let k = stride; k < n; k += stride) {
          const x = (k / n) * W;
          const y = H - (k / n) * H;
          ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, H); ctx.stroke();
          ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke();
        }

        // Pass 2: Crisp warm-amber dashed lattice lines
        ctx.strokeStyle = "rgba(251, 191, 36, 0.88)";
        ctx.lineWidth = 1.5 * scaleRatio;
        ctx.setLineDash([6 * scaleRatio, 5 * scaleRatio]);
        for (let k = stride; k < n; k += stride) {
          const x = (k / n) * W;
          const y = H - (k / n) * H;
          ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, H); ctx.stroke();
          ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke();
        }
        ctx.setLineDash([]);

        // Vertex intersection pins at moderate scales
        if (n <= 24) {
          for (let iy = 1; iy < n; iy++) {
            const y = H - (iy / n) * H;
            for (let ix = 1; ix < n; ix++) {
              const x = (ix / n) * W;
              ctx.fillStyle = "rgba(15, 23, 42, 0.9)";
              ctx.beginPath(); ctx.arc(x, y, 3.2 * scaleRatio, 0, 2 * Math.PI); ctx.fill();
              ctx.fillStyle = "#ffffff";
              ctx.beginPath(); ctx.arc(x, y, 1.8 * scaleRatio, 0, 2 * Math.PI); ctx.fill();
            }
          }
        }
        ctx.restore();
      }
    }

    rScale.addEventListener("input", () => { st.scale = parseFloat(rScale.value); drawVal10(); });
    interpPills.forEach(btn => {
      btn.addEventListener("click", () => {
        st.interp = parseInt(btn.getAttribute("data-interp"), 10);
        interpPills.forEach(b => b.classList.toggle("active", b === btn));
        drawVal10();
      });
    });
    bindToggleChip("p2ValGridChk", "p2ValGridChip", checked => {
      st.showGrid = checked;
      drawVal10();
    });

    drawVal10();
  }

  const cVal300 = document.getElementById("p2CanvasVal300");
  if (cVal300) {
    let st = { mode: 5, alpha: 50000.0, scale: 300.0, split: 0.50 };
    const rScale = document.getElementById("p2Val300Scale");
    const vScale = document.getElementById("p2Val300ScaleVal");

    function drawVal300() {
      if (vScale) vScale.textContent = Math.round(st.scale);
      renderShader(cVal300, st);
    }

    if (rScale) {
      rScale.addEventListener("input", () => {
        st.scale = parseFloat(rScale.value);
        drawVal300();
      });
    }

    bindSplitPane({
      wrapId: "p2Val300SplitWrap",
      dividerId: "p2Val300Divider",
      badgeLId: "p2Val300BadgeL",
      badgeRId: "p2Val300BadgeR",
      initialSplit: st.split,
      onSplit: val => {
        st.split = val;
        drawVal300();
      },
    });

    drawVal300();
  }

  // -------------------------------------------------------------------------
  // 8. Gradient Noise vs. Value Noise Sliding Split Explorer (#p2CanvasGrad, fig10)
  // -------------------------------------------------------------------------
  const cGrad = document.getElementById("p2CanvasGrad");
  if (cGrad) {
    let st = { mode: 6, alpha: 50000.0, scale: 10.0, split: 0.68, showVecs: false };
    const rScale = document.getElementById("p2GradScale");
    const vScale = document.getElementById("p2GradScaleVal");

    function bitInterJS(M, N) {
      M = ((M | (M << 8)) & 0x00ff00ff) >>> 0;
      M = ((M | (M << 4)) & 0x0f0f0f0f) >>> 0;
      M = ((M | (M << 2)) & 0x33333333) >>> 0;
      M = ((M | (M << 1)) & 0x55555555) >>> 0;
      N = ((N | (N << 8)) & 0x00ff00ff) >>> 0;
      N = ((N | (N << 4)) & 0x0f0f0f0f) >>> 0;
      N = ((N | (N << 2)) & 0x33333333) >>> 0;
      N = ((N | (N << 1)) & 0x55555555) >>> 0;
      return (M | ((N << 1) >>> 0)) >>> 0;
    }

    function randF(n, af) {
      const pf = f32(af * f32(Math.sin(f32(n))));
      return pf - Math.floor(pf);
    }

    function drawGrad() {
      vScale.textContent = Math.round(st.scale);
      renderShader(cGrad, st);

      if (st.showVecs && st.split > 0.01) {
        const ctx = cGrad.getContext("2d");
        const W = cGrad.width, H = cGrad.height;
        const n = Math.round(st.scale);
        const af = f32(st.alpha);
        const splitX = st.split * W;
        const scaleRatio = W / 1280;
        const stride = Math.max(1, Math.ceil(n / 18));
        const cellMin = Math.min(W / n, H / n) * stride;
        const len = cellMin * 0.44;

        ctx.save();
        // Clip vector field & lattice lines strictly to the Gradient Noise left pane
        ctx.beginPath();
        ctx.rect(0, 0, splitX, H);
        ctx.clip();

        // Subtle dual-pass lattice gridlines so vertex locations are anchored visually
        if (n <= 32) {
          ctx.strokeStyle = "rgba(15, 23, 42, 0.36)";
          ctx.lineWidth = 2.4 * scaleRatio;
          ctx.setLineDash([]);
          for (let k = stride; k < n; k += stride) {
            const gx = (k / n) * W;
            const gy = H - (k / n) * H;
            ctx.beginPath(); ctx.moveTo(gx, 0); ctx.lineTo(gx, H); ctx.stroke();
            ctx.beginPath(); ctx.moveTo(0, gy); ctx.lineTo(splitX, gy); ctx.stroke();
          }

          ctx.strokeStyle = "rgba(255, 255, 255, 0.34)";
          ctx.lineWidth = 1.2 * scaleRatio;
          ctx.setLineDash([5 * scaleRatio, 5 * scaleRatio]);
          for (let k = stride; k < n; k += stride) {
            const gx = (k / n) * W;
            const gy = H - (k / n) * H;
            ctx.beginPath(); ctx.moveTo(gx, 0); ctx.lineTo(gx, H); ctx.stroke();
            ctx.beginPath(); ctx.moveTo(0, gy); ctx.lineTo(splitX, gy); ctx.stroke();
          }
          ctx.setLineDash([]);
        }

        // High-contrast dual-stroke vectors (dark slate casing + bright amber-gold arrow + white vertex pin)
        ctx.lineCap = "round";
        ctx.lineJoin = "round";

        for (let iy = stride; iy < n; iy += stride) {
          const py = H - (iy / n) * H;
          for (let ix = stride; ix < n; ix += stride) {
            const px = (ix / n) * W;
            if (px - len > splitX) continue;

            const cp = 0.5 * (ix + iy) * (ix + iy + 1) + iy;
            const gx = -1 + 2 * randF(cp, af);
            const gy = -1 + 2 * randF(bitInterJS(ix, iy), af);
            const dx = gx * len;
            const dy = -gy * len; // flip Y for canvas coordinates
            const mag = Math.hypot(dx, dy);
            const ex = px + dx;
            const ey = py + dy;
            const ang = Math.atan2(dy, dx);
            const ah = Math.min(Math.max(8.5 * scaleRatio, len * 0.34), Math.max(6 * scaleRatio, mag * 0.72));
            const sxEnd = ex - Math.cos(ang) * (ah * 0.52);
            const syEnd = ey - Math.sin(ang) * (ah * 0.52);
            const w1x = ex - ah * Math.cos(ang - 0.52);
            const w1y = ey - ah * Math.sin(ang - 0.52);
            const w2x = ex - ah * Math.cos(ang + 0.52);
            const w2y = ey - ah * Math.sin(ang + 0.52);

            // Pass 1: Dark slate casing for crisp contrast over bright white lobes
            ctx.fillStyle = "rgba(15, 23, 42, 0.94)";
            ctx.strokeStyle = "rgba(15, 23, 42, 0.94)";

            if (mag > 2.0 * scaleRatio) {
              ctx.lineWidth = 6.2 * scaleRatio;
              ctx.beginPath();
              ctx.moveTo(px, py);
              ctx.lineTo(sxEnd, syEnd);
              ctx.stroke();

              ctx.lineWidth = 3.6 * scaleRatio;
              ctx.beginPath();
              ctx.moveTo(ex, ey);
              ctx.lineTo(w1x, w1y);
              ctx.lineTo(w2x, w2y);
              ctx.closePath();
              ctx.fill();
              ctx.stroke();
            }

            ctx.beginPath();
            ctx.arc(px, py, 5.2 * scaleRatio, 0, 2 * Math.PI);
            ctx.fill();

            // Pass 2: Cool sky-cyan shaft & head + crisp white lattice anchor dot
            if (mag > 2.0 * scaleRatio) {
              ctx.strokeStyle = "#5cc8ff";
              ctx.fillStyle = "#5cc8ff";
              ctx.lineWidth = 2.8 * scaleRatio;
              ctx.beginPath();
              ctx.moveTo(px, py);
              ctx.lineTo(sxEnd, syEnd);
              ctx.stroke();

              ctx.beginPath();
              ctx.moveTo(ex, ey);
              ctx.lineTo(w1x, w1y);
              ctx.lineTo(w2x, w2y);
              ctx.closePath();
              ctx.fill();
            }

            ctx.fillStyle = "#ffffff";
            ctx.beginPath();
            ctx.arc(px, py, 3.0 * scaleRatio, 0, 2 * Math.PI);
            ctx.fill();
          }
        }
        ctx.restore();
      }
    }

    rScale.addEventListener("input", () => { st.scale = parseFloat(rScale.value); drawGrad(); });
    bindToggleChip("p2GradVecChk", "p2GradVecChip", checked => {
      st.showVecs = checked;
      drawGrad();
    });
    bindSplitPane({
      wrapId: "p2GradSplitWrap",
      dividerId: "p2GradDivider",
      badgeLId: "p2GradBadgeL",
      badgeRId: "p2GradBadgeR",
      initialSplit: st.split,
      onSplit: val => {
        st.split = val;
        drawGrad();
      },
    });

    drawGrad();
  }
})();
