/* Lightweight in-browser Lean 4 source viewer with syntax highlighting, declaration jump, and #L deep-linking */
(() => {
  const stage = document.getElementById("leanCodeBody");
  const fileSelect = document.getElementById("leanFileSelect");
  const fileDd = document.getElementById("leanFileDd");
  const fileTrigger = document.getElementById("leanFileTrigger");
  const fileLabel = document.getElementById("leanFileLabel");
  const fileMenu = document.getElementById("leanFileMenu");
  const declDd = document.getElementById("leanDeclDd");
  const declTrigger = document.getElementById("leanDeclTrigger");
  const declLabel = document.getElementById("leanDeclLabel");
  const declMenu = document.getElementById("leanDeclMenu");
  const titleEl = document.getElementById("leanTitle");
  const statsEl = document.getElementById("leanStats");
  const rawBtn = document.getElementById("leanRawBtn");
  const copyBtn = document.getElementById("leanCopyBtn");
  if (!stage || !fileSelect) return;

  const ALLOWED = new Set(Array.from(fileSelect.options).map(o => o.value));
  const CHECK_SVG = '<svg class="lean-dd-check" viewBox="0 0 24 24" width="13" height="13" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><polyline points="20 6 9 17 4 12"/></svg>';

  const KW_SET = new Set([
    "import", "namespace", "section", "end", "open", "variable", "variables",
    "universe", "universes", "noncomputable", "private", "protected", "scoped",
    "local", "attribute", "theorem", "lemma", "def", "abbrev", "structure",
    "class", "instance", "inductive", "where", "let", "have", "show", "from",
    "by", "fun", "match", "with", "if", "then", "else", "for", "in", "do",
    "return", "mutual", "macro", "syntax", "elab", "example", "axiom", "opaque"
  ]);
  const TAC_SET = new Set([
    "intro", "intros", "exact", "exacts", "refine", "apply", "rw", "simp",
    "simp_all", "dsimp", "ring", "ring_nf", "linarith", "nlinarith", "norm_num",
    "positivity", "omega", "aesop", "decide", "cases", "rcases", "obtain",
    "induction", "constructor", "left", "right", "use", "ext", "funext",
    "congr", "calc", "suffices", "push_neg", "contrapose", "by_contra",
    "by_cases", "split_ifs", "gcongr", "measurability", "continuity",
    "filter_upwards", "simpa", "change", "clear", "specialize", "revert"
  ]);
  const TP_SET = new Set([
    "Prop", "Type", "Sort", "Nat", "Int", "Rat", "Real", "Complex", "Bool",
    "String", "Unit", "Fin", "Finset", "Set", "Multiset", "List", "Array",
    "Option", "Prod", "Sum", "Subtype", "Quot", "Filter", "Measure", "Matrix",
    "Polynomial", "ℕ", "ℤ", "ℚ", "ℝ", "ℂ"
  ]);
  const DECL_KWS = new Set(["theorem", "lemma", "def", "abbrev", "structure", "class", "inductive"]);

  function esc(s) {
    return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }

  function highlightLine(line, state) {
    let out = "";
    let i = 0;
    const n = line.length;
    let expectDeclName = false;

    while (i < n) {
      if (state.blockDepth > 0) {
        const openIdx = line.indexOf("/-", i);
        const closeIdx = line.indexOf("-/", i);
        if (closeIdx === -1 && openIdx === -1) {
          out += `<span class="cm">${esc(line.slice(i))}</span>`;
          return out;
        }
        if (openIdx !== -1 && (closeIdx === -1 || openIdx < closeIdx)) {
          out += `<span class="cm">${esc(line.slice(i, openIdx + 2))}</span>`;
          state.blockDepth++;
          i = openIdx + 2;
        } else {
          out += `<span class="cm">${esc(line.slice(i, closeIdx + 2))}</span>`;
          state.blockDepth--;
          i = closeIdx + 2;
        }
        continue;
      }

      // Line comment
      if (line[i] === "-" && line[i + 1] === "-") {
        out += `<span class="cm">${esc(line.slice(i))}</span>`;
        return out;
      }
      // Block comment start
      if (line[i] === "/" && line[i + 1] === "-") {
        state.blockDepth++;
        out += `<span class="cm">/-</span>`;
        i += 2;
        continue;
      }
      // String literal
      if (line[i] === '"') {
        let j = i + 1;
        while (j < n && line[j] !== '"') {
          if (line[j] === "\\") j++;
          j++;
        }
        j = Math.min(n, j + 1);
        out += `<span class="op">${esc(line.slice(i, j))}</span>`;
        i = j;
        continue;
      }

      // Identifier / keyword token (ASCII + common Lean Unicode letters/subscripts)
      const ch = line[i];
      if (/[A-Za-z_ℕℤℚℝℂα-ωΑ-Ω₀-₉']/.test(ch)) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_.'ℕℤℚℝℂα-ωΑ-Ω₀-₉!?]/.test(line[j])) j++;
        const tok = line.slice(i, j);
        if (expectDeclName) {
          out += `<span class="fn">${esc(tok)}</span>`;
          expectDeclName = false;
        } else if (KW_SET.has(tok)) {
          out += `<span class="kw">${esc(tok)}</span>`;
          if (DECL_KWS.has(tok)) expectDeclName = true;
        } else if (TAC_SET.has(tok)) {
          out += `<span class="tac">${esc(tok)}</span>`;
        } else if (TP_SET.has(tok)) {
          out += `<span class="tp">${esc(tok)}</span>`;
        } else {
          out += esc(tok);
        }
        i = j;
        continue;
      }

      // Whitespace preserves expectDeclName
      if (ch === " " || ch === "\t") {
        let j = i + 1;
        while (j < n && (line[j] === " " || line[j] === "\t")) j++;
        out += line.slice(i, j);
        i = j;
        continue;
      }

      expectDeclName = false;
      out += esc(ch);
      i++;
    }
    return out;
  }

  let currentRawText = "";

  const dropdowns = [
    { root: fileDd, trigger: fileTrigger, menu: fileMenu },
    { root: declDd, trigger: declTrigger, menu: declMenu }
  ].filter(d => d.root && d.trigger && d.menu);

  function closeAllMenus(exceptRoot) {
    dropdowns.forEach(d => {
      if (d.root !== exceptRoot) {
        d.menu.classList.remove("is-open");
        d.trigger.setAttribute("aria-expanded", "false");
      }
    });
  }

  function openMenu(d) {
    closeAllMenus(d.root);
    d.menu.classList.add("is-open");
    d.trigger.setAttribute("aria-expanded", "true");
    const active = d.menu.querySelector('.lean-dd-item[aria-selected="true"]') || d.menu.querySelector(".lean-dd-item");
    if (active) active.scrollIntoView({ block: "nearest" });
  }

  dropdowns.forEach(d => {
    d.trigger.addEventListener("click", e => {
      e.stopPropagation();
      if (d.menu.classList.contains("is-open")) {
        closeAllMenus(null);
      } else {
        openMenu(d);
      }
    });

    d.trigger.addEventListener("keydown", e => {
      if (e.key === "ArrowDown" || e.key === "ArrowUp") {
        e.preventDefault();
        openMenu(d);
        const items = Array.from(d.menu.querySelectorAll(".lean-dd-item"));
        if (!items.length) return;
        const sel = d.menu.querySelector('.lean-dd-item[aria-selected="true"]');
        (sel || items[e.key === "ArrowUp" ? items.length - 1 : 0]).focus();
      } else if (e.key === "Escape") {
        closeAllMenus(null);
      }
    });

    d.menu.addEventListener("keydown", e => {
      const items = Array.from(d.menu.querySelectorAll(".lean-dd-item"));
      const idx = items.indexOf(document.activeElement);
      if (e.key === "Escape") {
        e.preventDefault();
        closeAllMenus(null);
        d.trigger.focus();
      } else if (e.key === "ArrowDown") {
        e.preventDefault();
        if (items.length) items[(idx + 1 + items.length) % items.length].focus();
      } else if (e.key === "ArrowUp") {
        e.preventDefault();
        if (items.length) items[(idx - 1 + items.length) % items.length].focus();
      } else if (e.key === "Home") {
        e.preventDefault();
        if (items.length) items[0].focus();
      } else if (e.key === "End") {
        e.preventDefault();
        if (items.length) items[items.length - 1].focus();
      }
    });
  });

  document.addEventListener("click", e => {
    if (!e.target.closest(".lean-dd")) closeAllMenus(null);
  });

  function parseFileOption(opt) {
    const raw = (opt.textContent || opt.value).trim();
    const m = raw.match(/^(.*?)\s*\(([^()]+)\)$/);
    return m ? { name: m[1].trim(), meta: m[2].trim() } : { name: raw, meta: "" };
  }

  function renderFileMenu(activeVal) {
    if (!fileMenu) return;
    let html = "";
    const addOption = opt => {
      const val = opt.value;
      const { name, meta } = parseFileOption(opt);
      const selected = val === activeVal;
      html +=
        `<button type="button" class="lean-dd-item" role="option" data-value="${esc(val)}" aria-selected="${selected ? "true" : "false"}">` +
        `<span class="lean-dd-item-main"><span class="lean-dd-item-name">${esc(name)}</span></span>` +
        `<span class="lean-dd-meta">${meta ? `<span>${esc(meta)}</span>` : ""}${selected ? CHECK_SVG : ""}</span>` +
        `</button>`;
    };

    Array.from(fileSelect.children).forEach(child => {
      if (child.tagName === "OPTGROUP") {
        html += `<div class="lean-dd-group" role="presentation">${esc(child.label || "")}</div>`;
        Array.from(child.children).forEach(opt => {
          if (opt.tagName === "OPTION") addOption(opt);
        });
      } else if (child.tagName === "OPTION") {
        addOption(child);
      }
    });
    fileMenu.innerHTML = html;

    const activeOpt = Array.from(fileSelect.options).find(o => o.value === activeVal);
    if (fileLabel && activeOpt) {
      fileLabel.textContent = parseFileOption(activeOpt).name;
    }
  }

  if (fileMenu) {
    fileMenu.addEventListener("click", e => {
      const item = e.target.closest(".lean-dd-item");
      if (!item) return;
      const val = item.getAttribute("data-value");
      closeAllMenus(null);
      if (val && val !== fileSelect.value) {
        loadFile(val, true);
      }
    });
  }

  function renderDeclMenu(decls, activeLine) {
    if (!declMenu || !declLabel) return;
    if (!decls.length) {
      declLabel.textContent = "No declarations";
      declLabel.classList.add("is-placeholder");
      declMenu.innerHTML = `<div class="lean-dd-empty">No top-level declarations in this module.</div>`;
      return;
    }
    const activeDecl = activeLine ? decls.find(d => String(d.line) === String(activeLine)) : null;
    if (activeDecl) {
      declLabel.textContent = `${activeDecl.kind} ${activeDecl.name}`;
      declLabel.classList.remove("is-placeholder");
    } else {
      declLabel.textContent = `Jump to declaration (${decls.length})`;
      declLabel.classList.add("is-placeholder");
    }
    declMenu.innerHTML = decls.map(d => {
      const sel = activeDecl && activeDecl.line === d.line;
      return (
        `<button type="button" class="lean-dd-item" role="option" data-line="${d.line}" data-kind="${esc(d.kind)}" data-name="${esc(d.name)}" aria-selected="${sel ? "true" : "false"}">` +
        `<span class="lean-dd-item-main"><span class="lean-dd-kind">${esc(d.kind)}</span><span class="lean-dd-item-name">${esc(d.name)}</span></span>` +
        `<span class="lean-dd-meta"><span>L${d.line}</span>${sel ? CHECK_SVG : ""}</span>` +
        `</button>`
      );
    }).join("");
  }

  let currentDecls = [];

  if (declMenu) {
    declMenu.addEventListener("click", e => {
      const item = e.target.closest(".lean-dd-item");
      if (!item) return;
      const ln = item.getAttribute("data-line");
      closeAllMenus(null);
      if (!ln) return;
      renderDeclMenu(currentDecls, ln);
      window.history.replaceState(null, "", `${window.location.pathname}${window.location.search}#L${ln}`);
      scrollToHashLine();
    });
  }

  function scrollToHashLine() {
    const m = window.location.hash.match(/^#L(\d+)/);
    document.querySelectorAll(".lean-line.hl").forEach(el => el.classList.remove("hl"));
    if (!m) return;
    const row = document.getElementById("L" + m[1]);
    if (row) {
      row.classList.add("hl");
      row.scrollIntoView({ block: "center" });
    }
  }

  async function loadFile(relPath, pushUrl) {
    const clean = ALLOWED.has(relPath) ? relPath : fileSelect.options[0].value;
    fileSelect.value = clean;
    renderFileMenu(clean);
    titleEl.textContent = `formalizations/${clean}`;
    document.title = `${clean} — Lean 4 Source | Scott Kirila`;
    const rawUrl = "/formalizations/" + clean;
    const fname = clean.split("/").pop();
    rawBtn.setAttribute("href", rawUrl);
    rawBtn.setAttribute("download", fname);
    rawBtn.setAttribute("title", `Download ${fname}`);

    if (pushUrl) {
      const nextUrl = `/formalizations/?file=${encodeURIComponent(clean)}`;
      window.history.pushState({ file: clean }, "", nextUrl);
    }

    stage.innerHTML = `<div class="lean-loading">Loading ${esc(clean)}…</div>`;
    try {
      const resp = await fetch(rawUrl);
      if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
      const text = await resp.text();
      currentRawText = text;
      const lines = text.replace(/\r\n/g, "\n").split("\n");
      if (lines.length && lines[lines.length - 1] === "") lines.pop();

      const decls = [];
      const declRe = /^(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|structure|class)\s+([^\s({:]+)/;
      const st = { blockDepth: 0 };
      const htmlRows = new Array(lines.length);

      for (let idx = 0; idx < lines.length; idx++) {
        const ln = idx + 1;
        const raw = lines[idx];
        if (st.blockDepth === 0) {
          const dm = raw.match(declRe);
          if (dm) decls.push({ kind: dm[1], name: dm[2], line: ln });
        }
        const hl = highlightLine(raw, st);
        htmlRows[idx] =
          `<div class="lean-line" id="L${ln}">` +
          `<a class="lean-ln" href="#L${ln}" data-ln="${ln}">${ln}</a>` +
          `<span class="lean-src">${hl || " "}</span>` +
          `</div>`;
      }

      stage.innerHTML = htmlRows.join("");
      statsEl.textContent = `${lines.length.toLocaleString()} lines | ${decls.length} declarations`;

      currentDecls = decls;
      const hashMatch = window.location.hash.match(/^#L(\d+)/);
      renderDeclMenu(decls, hashMatch ? hashMatch[1] : null);

      scrollToHashLine();
    } catch (err) {
      stage.innerHTML = `<div class="lean-loading">Could not load ${esc(clean)} (${esc(String(err))}).</div>`;
    }
  }

  window.addEventListener("hashchange", scrollToHashLine);
  window.addEventListener("popstate", () => {
    const params = new URLSearchParams(window.location.search);
    loadFile(params.get("file") || fileSelect.options[0].value, false);
  });

  if (copyBtn) {
    copyBtn.addEventListener("click", async () => {
      if (!currentRawText) return;
      try {
        await navigator.clipboard.writeText(currentRawText);
        const labelEl = copyBtn.querySelector(".js-copy-label") || copyBtn;
        const orig = labelEl.textContent;
        labelEl.textContent = "Copied ✓";
        setTimeout(() => { labelEl.textContent = orig; }, 1400);
      } catch (_) {}
    });
  }

  const initParams = new URLSearchParams(window.location.search);
  loadFile(initParams.get("file") || fileSelect.options[0].value, false);
})();
