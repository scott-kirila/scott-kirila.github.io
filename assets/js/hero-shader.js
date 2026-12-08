/* Refined live GLSL analytic-gradient quintic-Hermite topographic contour field.
   Tuned to neutral obsidian (#0c0c0f) and warm alabaster (#faf9f6) with subtle
   cursor-proximity contour glow and zero sterile blueprint reticles. */
(() => {
  const canvas = document.getElementById("heroShader");
  if (!canvas) return;

  const reduceMotion = window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const gl = canvas.getContext("webgl", { alpha: false, antialias: false, depth: false, stencil: false, powerPreference: "low-power" });
  if (!gl) return;

  const vsSrc = `
    attribute vec2 a_pos;
    void main() {
      gl_Position = vec4(a_pos, 0.0, 1.0);
    }
  `;

  const fsSrc = `
    precision highp float;
    uniform vec2 u_res;
    uniform float u_time;
    uniform vec2 u_mouse;
    uniform float u_hover;
    uniform float u_light;

    vec2 hash2(vec2 p) {
      p = vec2(dot(p, vec2(127.1, 311.7)), dot(p, vec2(269.5, 183.3)));
      float a = 6.2831853 * fract(43758.5453123 * sin(p.x + 0.37 * p.y));
      return vec2(cos(a), sin(a));
    }

    vec3 noised(vec2 p) {
      vec2 i = floor(p);
      vec2 f = fract(p);

      vec2 u  = f * f * f * (f * (f * 6.0 - 15.0) + 10.0);
      vec2 du = 30.0 * f * f * (f * (f - 2.0) + 1.0);

      vec2 ga = hash2(i + vec2(0.0, 0.0));
      vec2 gb = hash2(i + vec2(1.0, 0.0));
      vec2 gc = hash2(i + vec2(0.0, 1.0));
      vec2 gd = hash2(i + vec2(1.0, 1.0));

      float va = dot(ga, f - vec2(0.0, 0.0));
      float vb = dot(gb, f - vec2(1.0, 0.0));
      float vc = dot(gc, f - vec2(0.0, 1.0));
      float vd = dot(gd, f - vec2(1.0, 1.0));

      float val = va + u.x * (vb - va) + u.y * (vc - va) + u.x * u.y * (va - vb - vc + vd);
      vec2 grad = ga + u.x * (gb - ga) + u.y * (gc - ga) + u.x * u.y * (ga - gb - gc + gd)
                + du * (u.yx * (va - vb - vc + vd) + vec2(vb, vc) - va);
      return vec3(val, grad);
    }

    void main() {
      vec2 frag = gl_FragCoord.xy;
      float scale = 1.0 / max(min(u_res.x, u_res.y), 420.0);
      vec2 uv = frag / u_res;
      float aspect = u_res.x / max(u_res.y, 1.0);

      float t = u_time * 0.024;
      vec2 drift = vec2(t * 0.48, -t * 0.22) + (u_mouse - 0.5) * 0.10;
      vec2 p = (frag - 0.5 * u_res) * (scale * 2.18) + drift;

      vec3 n1 = noised(p);
      vec3 n2 = noised(p * 2.02 + vec2(4.7, -2.3) - drift * 0.38);

      float wx = p.x * 0.78 + 0.28 * p.y - t * 0.55;
      float wave = 0.14 * sin(wx);
      vec2 dWave = 0.14 * cos(wx) * vec2(0.78, 0.28);

      float f = n1.x * 0.74 + n2.x * 0.28 + wave;
      vec2 gradP = n1.yz * 0.74 + n2.yz * (0.28 * 2.02) + dWave;
      float gradPx = max(length(gradP) * (scale * 2.18), 1e-5);

      float minorFreq = 10.0;
      float minorDist = abs(fract(f * minorFreq + 0.5) - 0.5) / (minorFreq * gradPx);
      float minorLine = 1.0 - smoothstep(0.35, 1.55, minorDist);

      float majorFreq = 2.5;
      float majorDist = abs(fract(f * majorFreq + 0.5) - 0.5) / (majorFreq * gradPx);
      float majorLine = 1.0 - smoothstep(0.45, 1.75, majorDist);

      // Subtle pointer-proximity contour illumination
      vec2 dMouse = (uv - u_mouse) * vec2(aspect, 1.0);
      float prox = exp(-dot(dMouse, dMouse) * 9.0) * u_hover;

      // Seamless bottom dissolve into exact CSS --paper
      float bottomDissolve = smoothstep(0.0, 0.34, uv.y);
      float textCalm = mix(0.42, 1.0, smoothstep(0.14, 0.70, uv.x));
      float mask = bottomDissolve * textCalm;

      // Exact match to CSS --paper: dark #0c0c0f, light #faf9f6
      vec3 darkBase  = vec3(12.0 / 255.0, 12.0 / 255.0, 15.0 / 255.0);
      vec3 darkTop   = vec3(18.0 / 255.0, 18.0 / 255.0, 23.0 / 255.0);
      vec3 lightBase = vec3(250.0 / 255.0, 249.0 / 255.0, 246.0 / 255.0);
      vec3 lightTop  = vec3(243.0 / 255.0, 241.0 / 255.0, 236.0 / 255.0);

      vec3 bgDark  = mix(darkBase,  darkTop,  bottomDissolve * (0.40 + 0.60 * uv.y));
      vec3 bgLight = mix(lightBase, lightTop, bottomDissolve * (0.40 + 0.60 * uv.y));
      vec3 col = mix(bgDark, bgLight, u_light);

      vec3 minorCol = mix(vec3(0.48, 0.49, 0.56), vec3(0.44, 0.44, 0.48), u_light);
      vec3 majorCol = mix(vec3(0.76, 0.78, 0.85), vec3(0.24, 0.25, 0.32), u_light);
      vec3 glowCol  = mix(vec3(0.60, 0.72, 0.96), vec3(0.22, 0.35, 0.66), u_light);

      float minorAlpha = mix(0.10, 0.08, u_light) + prox * mix(0.10, 0.08, u_light);
      float majorAlpha = mix(0.16, 0.13, u_light) + prox * mix(0.14, 0.11, u_light);

      col = mix(col, mix(minorCol, glowCol, prox * 0.65), minorLine * minorAlpha * mask);
      col = mix(col, mix(majorCol, glowCol, prox * 0.55), majorLine * majorAlpha * mask);
      col = mix(col, glowCol, prox * mix(0.028, 0.022, u_light) * bottomDissolve);

      gl_FragColor = vec4(col, 1.0);
    }
  `;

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
  if (!vs || !fs) return;

  const prog = gl.createProgram();
  gl.attachShader(prog, vs);
  gl.attachShader(prog, fs);
  gl.linkProgram(prog);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) return;

  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);

  const aPos = gl.getAttribLocation(prog, "a_pos");
  const uRes = gl.getUniformLocation(prog, "u_res");
  const uTime = gl.getUniformLocation(prog, "u_time");
  const uMouse = gl.getUniformLocation(prog, "u_mouse");
  const uHover = gl.getUniformLocation(prog, "u_hover");
  const uLight = gl.getUniformLocation(prog, "u_light");

  let targetMouse = [0.65, 0.55];
  let smoothMouse = [0.65, 0.55];
  let targetHover = 0.0;
  let smoothHover = 0.0;
  let visible = true;
  let lastDraw = 0;

  function isLightMode() {
    return document.documentElement.getAttribute("data-theme") === "light" ? 1.0 : 0.0;
  }

  function resize() {
    const rect = canvas.parentElement.getBoundingClientRect();
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.round(rect.width * dpr));
    const h = Math.max(1, Math.round(rect.height * dpr));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
      gl.viewport(0, 0, w, h);
    }
  }

  function renderFrame(ts) {
    gl.useProgram(prog);
    gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    gl.enableVertexAttribArray(aPos);
    gl.vertexAttribPointer(aPos, 2, gl.FLOAT, false, 0, 0);
    gl.uniform2f(uRes, canvas.width, canvas.height);
    gl.uniform1f(uTime, ts * 0.001);
    gl.uniform2f(uMouse, smoothMouse[0], smoothMouse[1]);
    gl.uniform1f(uHover, smoothHover);
    gl.uniform1f(uLight, isLightMode());
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  }

  resize();
  renderFrame(12000);

  window.addEventListener("resize", () => {
    resize();
    renderFrame(performance.now() + 12000);
  }, { passive: true });

  if ("MutationObserver" in window) {
    const mo = new MutationObserver(() => {
      renderFrame(performance.now() + 12000);
    });
    mo.observe(document.documentElement, { attributes: true, attributeFilter: ["data-theme"] });
  }

  if (reduceMotion) return;

  const host = canvas.parentElement;
  if (host) {
    host.addEventListener("pointermove", (e) => {
      const r = host.getBoundingClientRect();
      if (r.width > 0 && r.height > 0) {
        targetMouse[0] = (e.clientX - r.left) / r.width;
        targetMouse[1] = 1.0 - (e.clientY - r.top) / r.height;
        targetHover = 1.0;
      }
    }, { passive: true });
    host.addEventListener("pointerleave", () => {
      targetHover = 0.0;
    }, { passive: true });
  }

  if ("IntersectionObserver" in window) {
    const io = new IntersectionObserver((entries) => {
      visible = entries.some(en => en.isIntersecting);
    }, { threshold: 0.01 });
    io.observe(canvas);
  }

  function loop(now) {
    requestAnimationFrame(loop);
    if (!visible || document.hidden) return;
    if (now - lastDraw < 34) return;
    lastDraw = now;
    smoothMouse[0] += (targetMouse[0] - smoothMouse[0]) * 0.07;
    smoothMouse[1] += (targetMouse[1] - smoothMouse[1]) * 0.07;
    smoothHover += (targetHover - smoothHover) * 0.06;
    renderFrame(now + 12000);
  }
  requestAnimationFrame(loop);
})();
