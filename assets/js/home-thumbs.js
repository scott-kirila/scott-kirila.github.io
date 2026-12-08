/* Renders the procedural 2D Gradient Noise + Lattice Vectors | Z-Order Noise card thumbnail
   at 2x HiDPI resolution (960x340) with unnormalized [-1, 1]^2 lattice gradients matching
   Shader Randomness: Part 2 and crisp high-contrast arrows (one-shot on load, 0% idle CPU). */
(() => {
  const canvases = document.querySelectorAll("canvas.js-shader-thumb");
  if (!canvases.length) return;

  const f32 = Math.fround;

  function bitInterleave(M, N) {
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

  function rand1(n, af) {
    const pf = f32(af * f32(Math.sin(f32(n))));
    return pf - Math.floor(pf);
  }

  function cantor(x, y) {
    const s = f32(x + y);
    return f32(f32(0.5 * f32(s * f32(s + 1.0))) + y);
  }

  function randInter(ix, iy, af) {
    return rand1(bitInterleave(ix < 0 ? 0 : ix | 0, iy < 0 ? 0 : iy | 0), af);
  }

  canvases.forEach(canvas => {
    const W = 960;
    const H = 340;
    if (canvas.width !== W) canvas.width = W;
    if (canvas.height !== H) canvas.height = H;
    const ctx = canvas.getContext("2d");
    const img = ctx.createImageData(W, H);
    const u32 = new Uint32Array(img.data.buffer);
    const af = f32(50000.0);
    const scaleX = 7.5;
    const scaleY = scaleX * (H / W);
    const splitFrac = 0.67;

    for (let py = 0; py < H; py++) {
      const v = (H - 1 - py + 0.5) / H;
      for (let px = 0; px < W; px++) {
        const u = (px + 0.5) / W;
        let val = 0.0;
        if (u < splitFrac) {
          const sx = scaleX * u, sy = scaleY * v;
          const ix = Math.floor(sx), iy = Math.floor(sy);
          const fx = sx - ix, fy = sy - iy;
          const cx = fx * fx * (3 - 2 * fx), cy = fy * fy * (3 - 2 * fy);
          const g = (gx, gy, dx, dy) => {
            const vx = -1 + 2 * rand1(cantor(gx, gy), af);
            const vy = -1 + 2 * randInter(gx, gy, af);
            return vx * dx + vy * dy;
          };
          const d00 = g(ix, iy, fx, fy), d10 = g(ix + 1, iy, fx - 1, fy);
          const d01 = g(ix, iy + 1, fx, fy - 1), d11 = g(ix + 1, iy + 1, fx - 1, fy - 1);
          const nx0 = d00 + (d10 - d00) * cx, nx1 = d01 + (d11 - d01) * cx;
          // Slightly lift & calm contrast so crisp arrows pop cleanly across the lattice
          val = Math.min(1, Math.max(0, 0.46 + 0.44 * (nx0 + (nx1 - nx0) * cy)));
        } else {
          // Right third: Z-order bit-interleaved discrete noise
          const dx = Math.floor(126 * u), dy = Math.floor(126 * (H / W) * v);
          val = 0.10 + 0.80 * randInter(dx, dy, af);
        }
        const c = Math.max(0, Math.min(255, (val * 255) | 0));
        u32[py * W + px] = (255 << 24) | (c << 16) | (c << 8) | c;
      }
    }
    ctx.putImageData(img, 0, 0);

    const splitX = Math.round(splitFrac * W);
    ctx.save();
    ctx.beginPath();
    ctx.rect(0, 0, splitX, H);
    ctx.clip();

    // Subtle crisp lattice grid
    ctx.strokeStyle = "rgba(255, 255, 255, 0.24)";
    ctx.lineWidth = 1.5;
    ctx.setLineDash([7, 7]);
    for (let ix = 1; ix <= Math.floor(scaleX * splitFrac); ix++) {
      const gx = (ix / scaleX) * W;
      ctx.beginPath(); ctx.moveTo(gx, 0); ctx.lineTo(gx, H); ctx.stroke();
    }
    for (let iy = 1; iy <= Math.floor(scaleY); iy++) {
      const gy = H - (iy / scaleY) * H;
      ctx.beginPath(); ctx.moveTo(0, gy); ctx.lineTo(splitX, gy); ctx.stroke();
    }
    ctx.setLineDash([]);

    // Unnormalized [-1, 1]^2 lattice gradient arrows at crisp 2x resolution
    const cellPx = W / scaleX;
    const len = cellPx * 0.46;
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    for (let iy = 1; iy <= Math.floor(scaleY); iy++) {
      const py = H - (iy / scaleY) * H;
      if (py < 24 || py > H - 24) continue;
      for (let ix = 1; ix <= Math.floor(scaleX * splitFrac); ix++) {
        const px = (ix / scaleX) * W;
        if (px > splitX - 24) continue;
        const gx = -1 + 2 * rand1(cantor(ix, iy), af);
        const gy = -1 + 2 * randInter(ix, iy, af);
        const dx = gx * len;
        const dy = -gy * len;
        const mag = Math.hypot(dx, dy);
        const ex = px + dx;
        const ey = py + dy;
        const ang = Math.atan2(dy, dx);
        const ah = Math.min(Math.max(12, len * 0.28), Math.max(9, mag * 0.58));

        // Dark outer casing for high legibility over both light and dark noise cells
        ctx.strokeStyle = "rgba(10, 11, 16, 0.92)";
        ctx.fillStyle = "rgba(10, 11, 16, 0.92)";
        ctx.lineWidth = 7.4;
        ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(ex, ey); ctx.stroke();
        if (mag > 4) {
          const tipX = ex + 2.2 * Math.cos(ang);
          const tipY = ey + 2.2 * Math.sin(ang);
          ctx.beginPath();
          ctx.moveTo(tipX, tipY);
          ctx.lineTo(tipX - (ah + 3.2) * Math.cos(ang - 0.50), tipY - (ah + 3.2) * Math.sin(ang - 0.50));
          ctx.lineTo(tipX - (ah + 3.2) * Math.cos(ang + 0.50), tipY - (ah + 3.2) * Math.sin(ang + 0.50));
          ctx.closePath(); ctx.fill();
        }

        // Crisp luminous cyan-sky vector shaft & head
        ctx.strokeStyle = "#62d6ff";
        ctx.fillStyle = "#62d6ff";
        ctx.lineWidth = 3.6;
        ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(ex, ey); ctx.stroke();
        if (mag > 4) {
          ctx.beginPath();
          ctx.moveTo(ex, ey);
          ctx.lineTo(ex - ah * Math.cos(ang - 0.46), ey - ah * Math.sin(ang - 0.46));
          ctx.lineTo(ex - ah * Math.cos(ang + 0.46), ey - ah * Math.sin(ang + 0.46));
          ctx.closePath(); ctx.fill();
        }

        // Crisp lattice anchor dot
        ctx.fillStyle = "rgba(10, 11, 16, 0.92)";
        ctx.beginPath(); ctx.arc(px, py, 5.2, 0, 2 * Math.PI); ctx.fill();
        ctx.fillStyle = "#ffffff";
        ctx.beginPath(); ctx.arc(px, py, 3.2, 0, 2 * Math.PI); ctx.fill();
      }
    }
    ctx.restore();

    // Clean vertical split divider
    ctx.strokeStyle = "rgba(255, 255, 255, 0.92)";
    ctx.lineWidth = 3;
    ctx.beginPath();
    ctx.moveTo(splitX, 0);
    ctx.lineTo(splitX, H);
    ctx.stroke();
  });
})();
