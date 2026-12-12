/* 1. Click-to-copy email button: decodes address only on explicit click so static, idle-DOM, and hover scrapers see zero email strings.
   2. Wires up the unified dark/light theme toggle ([data-theme-toggle]).
   3. Drives subtle Bento card pointer glow (.glow-card) and the responsive winding chronological career path (.career-journey). */
(() => {
  const links = document.querySelectorAll("[data-email-link]");
  if (links.length) {
    const K = 0x5a;
    const A = [41, 57, 53, 46, 46, 119, 49, 51, 40, 51, 54, 59, 26, 42, 55, 116, 55, 63];
    const dec = arr => arr.map(b => String.fromCharCode(b ^ K)).join("");

    async function copyText(text) {
      if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
        try {
          await navigator.clipboard.writeText(text);
          return true;
        } catch (_) {}
      }
      try {
        const ta = document.createElement("textarea");
        ta.value = text;
        ta.setAttribute("readonly", "");
        ta.style.position = "fixed";
        ta.style.opacity = "0";
        document.body.appendChild(ta);
        ta.select();
        const ok = document.execCommand("copy");
        document.body.removeChild(ta);
        return ok;
      } catch (_) {
        return false;
      }
    }

    links.forEach(el => {
      let resetTimer = null;
      let restoreTipTimer = null;
      const defaultTip = el.getAttribute("data-tooltip") || "Copy email";
      const defaultAria = el.getAttribute("aria-label") || "Copy email address";
      el.addEventListener("pointerleave", () => {
        el.classList.remove("suppress-tip");
      });
      el.addEventListener("click", async e => {
        e.preventDefault();
        if (e.isTrusted === false) return;
        el.blur();
        const addr = dec(A);
        const copied = await copyText(addr);
        const msg = copied ? `Copied ${addr} ✓` : addr;
        if (resetTimer) clearTimeout(resetTimer);
        if (restoreTipTimer) clearTimeout(restoreTipTimer);
        el.classList.remove("suppress-tip");
        el.setAttribute("data-tooltip", msg);
        el.setAttribute("aria-label", msg);
        el.classList.add("is-copied");
        resetTimer = setTimeout(() => {
          el.classList.add("suppress-tip");
          el.classList.remove("is-copied");
          restoreTipTimer = setTimeout(() => {
            el.setAttribute("data-tooltip", defaultTip);
            el.setAttribute("aria-label", defaultAria);
          }, 180);
        }, 2400);
      });
    });
  }

  const toggleBtns = document.querySelectorAll("[data-theme-toggle]");
  if (toggleBtns.length) {
    const root = document.documentElement;
    function syncToggleLabels() {
      const isLight = root.getAttribute("data-theme") === "light";
      const label = isLight ? "Dark theme" : "Light theme";
      toggleBtns.forEach(btn => {
        btn.setAttribute("aria-label", "Switch to " + label.toLowerCase());
        btn.setAttribute("data-tooltip", label);
      });
    }
    syncToggleLabels();

    toggleBtns.forEach(btn => {
      btn.addEventListener("click", () => {
        const next = root.getAttribute("data-theme") === "light" ? "dark" : "light";
        if (next === "light") {
          root.setAttribute("data-theme", "light");
        } else {
          root.removeAttribute("data-theme");
        }
        try {
          localStorage.setItem("sk-theme", next);
        } catch (_) {}
        syncToggleLabels();
        btn.blur();
      });
    });
  }

  // Mobile floating-pill popover menu (below 680px)
  const siteNav = document.querySelector(".site-nav");
  const navInner = siteNav && siteNav.querySelector(".site-nav-inner");
  const navLinksBox = navInner && navInner.querySelector(".nav-links");
  if (siteNav && navInner && navLinksBox) {
    const pageAnchors = Array.from(navLinksBox.querySelectorAll(":scope > a"));
    if (pageAnchors.length) {
      const menuBtn = document.createElement("button");
      menuBtn.type = "button";
      menuBtn.className = "nav-menu-btn";
      menuBtn.setAttribute("aria-label", "Toggle navigation menu");
      menuBtn.setAttribute("aria-expanded", "false");
      const iconOpen = '<svg viewBox="0 0 24 24" width="15" height="15" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><path d="M4 7h16M4 12h16M4 17h16"/></svg>';
      const iconClose = '<svg viewBox="0 0 24 24" width="15" height="15" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><path d="M6 6l12 12M18 6l-12 12"/></svg>';
      menuBtn.innerHTML = iconOpen;

      const drawer = document.createElement("div");
      drawer.className = "nav-mobile-drawer";
      pageAnchors.forEach(a => {
        const clone = a.cloneNode(true);
        clone.addEventListener("click", () => setOpen(false));
        drawer.appendChild(clone);
      });

      function setOpen(open) {
        siteNav.classList.toggle("is-open", open);
        menuBtn.setAttribute("aria-expanded", open ? "true" : "false");
        menuBtn.innerHTML = open ? iconClose : iconOpen;
      }

      menuBtn.addEventListener("click", e => {
        e.stopPropagation();
        setOpen(!siteNav.classList.contains("is-open"));
      });
      document.addEventListener("click", e => {
        if (siteNav.classList.contains("is-open") && !navInner.contains(e.target)) {
          setOpen(false);
        }
      });
      document.addEventListener("keydown", e => {
        if (e.key === "Escape" && siteNav.classList.contains("is-open")) {
          setOpen(false);
        }
      });

      navInner.appendChild(menuBtn);
      navInner.appendChild(drawer);
    }

    // Smart auto-hide floating pill navbar on scroll down, reveal on scroll up
    let lastY = window.scrollY || 0;
    let downAccum = 0;
    let upAccum = 0;
    let ticking = false;

    function updateNavScroll() {
      ticking = false;
      const y = Math.max(0, window.scrollY || 0);
      const dy = y - lastY;
      lastY = y;

      siteNav.classList.toggle("is-scrolled", y > 24);

      if (y <= 72 || siteNav.classList.contains("is-open") || siteNav.contains(document.activeElement)) {
        siteNav.classList.remove("is-hidden");
        downAccum = 0;
        upAccum = 0;
        return;
      }

      if (dy > 0) {
        downAccum += dy;
        upAccum = 0;
        if (y > 140 && downAccum >= 28) {
          siteNav.classList.add("is-hidden");
        }
      } else if (dy < 0) {
        upAccum += -dy;
        downAccum = 0;
        if (upAccum >= 18) {
          siteNav.classList.remove("is-hidden");
        }
      }
    }

    window.addEventListener("scroll", () => {
      if (!ticking) {
        ticking = true;
        requestAnimationFrame(updateNavScroll);
      }
    }, { passive: true });

    siteNav.addEventListener("focusin", () => {
      siteNav.classList.remove("is-hidden");
    });

    updateNavScroll();
  }

  // Tactile cursor spotlight on rounded Bento surfaces
  document.querySelectorAll(".glow-card").forEach(card => {
    card.addEventListener("pointermove", e => {
      const r = card.getBoundingClientRect();
      card.style.setProperty("--mx", (e.clientX - r.left) + "px");
      card.style.setProperty("--my", (e.clientY - r.top) + "px");
    }, { passive: true });
  });

  // Responsive winding cubic-Bezier chronological career path
  const stage = document.querySelector(".career-journey-stage");
  if (stage) {
    const svg = stage.querySelector(".career-path-svg");
    const track = stage.querySelector(".career-path-track");
    const flow = stage.querySelector(".career-path-flow");
    const chevronsGroup = stage.querySelector(".career-path-chevrons");
    const dots = Array.from(stage.querySelectorAll(".career-dot"));

    function layoutCareerPath() {
      if (!svg || !track || !flow || dots.length < 2) return;
      const sr = stage.getBoundingClientRect();
      if (sr.width < 10 || sr.height < 10) return;

      svg.setAttribute("viewBox", "0 0 " + sr.width.toFixed(1) + " " + sr.height.toFixed(1));
      const pts = dots.map(d => {
        const dr = d.getBoundingClientRect();
        return {
          x: dr.left - sr.left + dr.width * 0.5,
          y: dr.top - sr.top + dr.height * 0.5
        };
      });

      const isVertical = Math.abs(pts[pts.length - 1].y - pts[0].y) > Math.abs(pts[pts.length - 1].x - pts[0].x);
      let dStr = "M " + pts[0].x.toFixed(1) + " " + pts[0].y.toFixed(1);
      const chevronParts = [];

      for (let i = 0; i < pts.length - 1; i++) {
        const a = pts[i];
        const b = pts[i + 1];
        let c1x, c1y, c2x, c2y;
        if (isVertical) {
          const midY = (a.y + b.y) * 0.5;
          const sway = (i % 2 === 0 ? 1 : -1) * Math.min(28, sr.width * 0.08);
          c1x = a.x + sway;
          c1y = midY;
          c2x = b.x - sway;
          c2y = midY;
        } else {
          const dx = b.x - a.x;
          c1x = a.x + dx * 0.48;
          c1y = a.y;
          c2x = b.x - dx * 0.48;
          c2y = b.y;
        }

        dStr += " C " + c1x.toFixed(1) + " " + c1y.toFixed(1) + ", " + c2x.toFixed(1) + " " + c2y.toFixed(1) + ", " + b.x.toFixed(1) + " " + b.y.toFixed(1);

        // Exact cubic Bezier midpoint (t = 0.5) position & tangent angle for subtle directional chevron
        const mx = 0.125 * a.x + 0.375 * c1x + 0.375 * c2x + 0.125 * b.x;
        const my = 0.125 * a.y + 0.375 * c1y + 0.375 * c2y + 0.125 * b.y;
        const tx = 0.75 * (c1x - a.x) + 1.5 * (c2x - c1x) + 0.75 * (b.x - c2x);
        const ty = 0.75 * (c1y - a.y) + 1.5 * (c2y - c1y) + 0.75 * (b.y - c2y);
        const deg = (Math.atan2(ty, tx) * 180) / Math.PI;
        chevronParts.push(
          '<g transform="translate(' + mx.toFixed(1) + " " + my.toFixed(1) + ") rotate(" + deg.toFixed(1) + ')">' +
          '<path d="M -4 -3.4 L 2.2 0 L -4 3.4" fill="none" stroke="currentColor" stroke-width="1.65" stroke-linecap="round" stroke-linejoin="round"/></g>'
        );
      }

      track.setAttribute("d", dStr);
      flow.setAttribute("d", dStr);
      if (chevronsGroup) {
        chevronsGroup.innerHTML = chevronParts.join("");
      }
    }

    layoutCareerPath();
    if ("ResizeObserver" in window) {
      const ro = new ResizeObserver(() => layoutCareerPath());
      ro.observe(stage);
    } else {
      window.addEventListener("resize", layoutCareerPath, { passive: true });
    }
    if (document.fonts && document.fonts.ready) {
      document.fonts.ready.then(layoutCareerPath);
    }
  }
})();
