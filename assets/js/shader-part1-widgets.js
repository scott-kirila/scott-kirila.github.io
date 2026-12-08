/* Interactive Folded-Arcsine Equidistribution Widget for Shader Randomness: Part 1
   Uses real KaTeX for math readouts & axis labels and clean tabular sans for SVG ticks. */
(() => {
  const svg = document.getElementById("p1HistSvg");
  const slider = document.getElementById("p1AlphaRange");
  const readout = document.getElementById("p1AlphaVal");
  const statsBox = document.getElementById("p1Stats");
  const presetBtns = document.querySelectorAll("[data-alpha]");
  if (!svg || !slider) return;

  const NBINS = 20;
  const BW = 1.0 / NBINS;
  const NSAMP = 100000;
  const X0 = 46, X1 = 660, Y_TOP = 12, Y_BASE = 186;
  const Y_MAX = 1.75;
  const TICK_FONT = "Inter,-apple-system,BlinkMacSystemFont,sans-serif";

  const xOf = v => X0 + v * (X1 - X0);
  const yOf = d => Y_BASE - (Math.min(Math.max(d, 0), Y_MAX) / Y_MAX) * (Y_BASE - Y_TOP);

  // Precompute sin(1), ..., sin(NSAMP) once so scrubbing alpha stays instant
  const sinTable = new Float64Array(NSAMP);
  for (let i = 0; i < NSAMP; i++) {
    sinTable[i] = Math.sin(i + 1);
  }

  function arcsineCdf(y, alpha) {
    if (y <= -alpha) return 0.0;
    if (y >= alpha) return 1.0;
    return 0.5 + Math.asin(y / alpha) / Math.PI;
  }

  function exactBinDensities(alpha) {
    const out = new Float64Array(NBINS);
    if (alpha > 800) {
      out.fill(1.0);
      return out;
    }
    const kMin = Math.floor(-alpha) - 1;
    const kMax = Math.ceil(alpha) + 1;
    for (let b = 0; b < NBINS; b++) {
      const a0 = b * BW;
      const a1 = (b + 1) * BW;
      let prob = 0.0;
      for (let k = kMin; k <= kMax; k++) {
        const lo = k + a0;
        const hi = k + a1;
        if (hi <= -alpha || lo >= alpha) continue;
        prob += arcsineCdf(hi, alpha) - arcsineCdf(lo, alpha);
      }
      out[b] = prob / BW;
    }
    return out;
  }

  function formatAlpha(a) {
    if (a < 10) return a.toFixed(1);
    return Math.round(a).toLocaleString();
  }

  function renderTex(el, tex, fallback) {
    if (!el) return;
    if (window.katex && typeof window.katex.render === "function") {
      try {
        window.katex.render(tex, el, { throwOnError: false });
        return;
      } catch (_) {}
    }
    el.textContent = fallback;
  }

  let lastAlpha = 10;

  function render(alpha) {
    lastAlpha = alpha;
    if (readout) readout.textContent = formatAlpha(alpha);

    const counts = new Uint32Array(NBINS);
    for (let i = 0; i < NSAMP; i++) {
      const prod = alpha * sinTable[i];
      let fr = prod - Math.floor(prod);
      if (fr < 0) fr += 1.0;
      let b = (fr * NBINS) | 0;
      if (b >= NBINS) b = NBINS - 1;
      counts[b]++;
    }

    const empDens = new Float64Array(NBINS);
    let maxDev = 0.0;
    for (let b = 0; b < NBINS; b++) {
      empDens[b] = counts[b] / (NSAMP * BW);
      const dev = Math.abs(empDens[b] - 1.0);
      if (dev > maxDev) maxDev = dev;
    }

    const thDens = exactBinDensities(alpha);

    // Update crisp HTML/KaTeX stats bar above the SVG
    if (statsBox) {
      const endBias = (0.5 * (empDens[0] + empDens[NBINS - 1])).toFixed(2);
      const midDens = (0.5 * (empDens[9] + empDens[10])).toFixed(2);
      const alphaTex = alpha < 10 ? alpha.toFixed(1) : Math.round(alpha).toString().replace(/\B(?=(\d{3})+(?!\d))/g, "{,}");
      const sMain = statsBox.querySelector("[data-p1-main]");
      const sDev = statsBox.querySelector("[data-p1-dev]");
      renderTex(
        sMain,
        `\\alpha = ${alphaTex}\\;(n = 1\\ldots 100{,}000):\\; \\text{edge} = ${endBias},\\; \\text{center} = ${midDens}`,
        `α = ${formatAlpha(alpha)} (n = 1..100,000): edge = ${endBias}, center = ${midDens}`
      );
      renderTex(
        sDev,
        `\\max|\\text{density} - 1| = ${maxDev.toFixed(3)}`,
        `max |density − 1| = ${maxDev.toFixed(3)}`
      );
    }

    let out = "";

    // Horizontal gridlines & Y ticks
    [0.5, 1.0, 1.5].forEach(yt => {
      const y = yOf(yt).toFixed(1);
      const isOne = Math.abs(yt - 1.0) < 1e-6;
      if (!isOne) {
        out += `<line x1="${X0}" y1="${y}" x2="${X1}" y2="${y}" stroke="var(--svg-grid)" stroke-width="1"/>`;
      }
      out += `<text x="${X0 - 8}" y="${(parseFloat(y) + 3.5).toFixed(1)}" fill="var(--svg-muted)" font-family="${TICK_FONT}" font-size="10.5" text-anchor="end">${yt.toFixed(1)}</text>`;
    });
    out += `<text x="${X0 - 8}" y="${Y_BASE + 3.5}" fill="var(--svg-muted)" font-family="${TICK_FONT}" font-size="10.5" text-anchor="end">0</text>`;
    out += `<text x="14" y="${0.5 * (Y_TOP + Y_BASE)}" fill="var(--svg-muted)" font-family="${TICK_FONT}" font-size="10.5" text-anchor="middle" transform="rotate(-90 14 ${0.5 * (Y_TOP + Y_BASE)})">Density</text>`;

    // Empirical histogram bars
    const barSlot = (X1 - X0) / NBINS;
    for (let b = 0; b < NBINS; b++) {
      const d = empDens[b];
      const x = (X0 + b * barSlot + 0.7).toFixed(1);
      const y = yOf(d).toFixed(1);
      const h = Math.max(0, Y_BASE - parseFloat(y)).toFixed(1);
      out += `<rect x="${x}" y="${y}" width="${(barSlot - 1.4).toFixed(1)}" height="${h}" fill="var(--svg-bar-fill)" fill-opacity="0.30" stroke="var(--svg-bar-stroke)" stroke-opacity="0.85" stroke-width="0.9"/>`;
    }

    // Limiting Uniform(0, 1) dashed line at density = 1.0
    const yUni = yOf(1.0).toFixed(1);
    out += `<line x1="${X0}" y1="${yUni}" x2="${X1}" y2="${yUni}" stroke="var(--svg-curve)" stroke-width="1.6" stroke-dasharray="5 4"/>`;

    // Exact folded-arcsine bin-average curve
    const pts = [];
    for (let b = 0; b < NBINS; b++) {
      const cx = xOf((b + 0.5) * BW).toFixed(1);
      const cy = yOf(thDens[b]).toFixed(1);
      pts.push(`${cx},${cy}`);
    }
    out += `<path d="M ${pts.join(" L ")}" fill="none" stroke="var(--svg-exact)" stroke-width="1.5" stroke-opacity="0.82"/>`;

    // X axis & ticks
    out += `<line x1="${X0}" y1="${Y_BASE}" x2="${X1}" y2="${Y_BASE}" stroke="var(--svg-axis)" stroke-width="1"/>`;
    [0.0, 0.2, 0.4, 0.6, 0.8, 1.0].forEach(v => {
      const x = xOf(v).toFixed(1);
      out += `<line x1="${x}" y1="${Y_BASE}" x2="${x}" y2="${Y_BASE + 4}" stroke="var(--svg-axis)" stroke-width="1"/>`;
      out += `<text x="${x}" y="${Y_BASE + 17}" fill="var(--svg-muted)" font-family="${TICK_FONT}" font-size="10.5" text-anchor="middle">${v.toFixed(1)}</text>`;
    });

    svg.innerHTML = out;
  }

  function syncActivePill(alpha) {
    presetBtns.forEach(btn => {
      const p = parseFloat(btn.getAttribute("data-alpha"));
      btn.classList.toggle("active", Math.abs(Math.log10(alpha) - Math.log10(p)) < 0.015);
    });
  }

  slider.addEventListener("input", () => {
    const logA = parseFloat(slider.value);
    const alpha = Math.pow(10, logA);
    syncActivePill(alpha);
    render(alpha);
  });

  presetBtns.forEach(btn => {
    btn.addEventListener("click", () => {
      const alpha = parseFloat(btn.getAttribute("data-alpha"));
      slider.value = Math.log10(alpha).toFixed(4);
      syncActivePill(alpha);
      render(alpha);
    });
  });

  render(10);
  window.addEventListener("load", () => render(lastAlpha));
})();
