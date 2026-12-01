#!/usr/bin/env python3
"""Trim and flatten the Erdős 456 (i) disproof into Mathlib-only Lean files.

Inputs: the needed-declaration table produced by Deps.lean (module, constant, start line, end line),
the LeanLab sources (goldbach-lean, entry bombierivinogradov1965) and our Erdos456Work sources.

Output: one plain (non-`module`) Lean file per needed module under <out>/Flat/..., each importing
Mathlib and its flattened dependencies, plus <out>/order.txt (a topological order for concatenation).
Every file is self-contained: comments stripped, unneeded declarations removed, notation expanded,
module-system syntax removed, attributes reduced to what Left to Solve's lint allows, scopes closed.

Usage: flatten.py --deps deps.tsv --leanlab DIR --ours DIR --out DIR --target {435,433}
"""
import argparse
import collections
import os
import re
import sys

IDENT = r"\w'!?₀-₉ₐ-ₜᵢ-ᵪⱼ"
DECL_KW = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "example",
           "alias", "irreducible_def", "opaque", "axiom"}
MODIFIERS = {"private", "protected", "noncomputable", "public", "partial", "unsafe", "nonrec", "scoped", "local"}
SCOPE_KW = {"namespace", "section", "end", "mutual"}
DROP_OPTIONS = {"lang.lemmaCmd", "quotPrecheck", "autoImplicit", "relaxedAutoImplicit", "linter.style.multiGoal",
                "linter.style.longLine", "linter.unusedVariables", "linter.style.setOption"}
KEEP_OPTIONS = {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
V435_ONLY_OPTIONS = {"backward.isDefEq.respectTransparency"}

warnings = []

# Version-independent source fixes, applied before transforming: (module, old, new).
PATCHES = [
    # @[fun_prop] on aestronglyMeasurable_B1 is not allowed; hand it to fun_prop as a hypothesis.
    ("LeanLab.PNTPort.StrongPNT.EulerMaclaurin",
     "apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)",
     "apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)\n"
     "    (by have := aestronglyMeasurable_B1; fun_prop) (M := 1 / 2)"),
] + [
    # `attribute [fun_prop] Continuous.const_cpow` is not allowed; state the two instances as hypotheses.
    (mod,
     "      fun_prop (disch := simp[i_eq_zero, x_neq_zero])",
     "      have hi : Continuous fun t : ℝ => (i : ℂ) ^ ((σ : ℂ) + t * I) :=\n"
     "        Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast i_eq_zero))\n"
     "      have hX : Continuous fun t : ℝ => (X : ℂ) ^ ((σ : ℂ) + t * I) :=\n"
     "        Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast x_neq_zero))\n"
     "      fun_prop (disch := simp[i_eq_zero, x_neq_zero])")
    for mod in ("LeanLab.PNTPort.StrongPNT.MediumPNT", "LeanLab.PNTPort.PsiChi.SmoothedDirichlet")
]


# Declarations referenced only through `open` from another module: (module, full name).
FORCE_KEEP = set()


# Regex fixes: (module, pattern, replacement). Flat files import all of Mathlib, so some names become ambiguous.
REGEX_PATCHES = [
    ("LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles", r"(?<![\w.])arctan\b", "Real.arctan"),
    ("LeanLab.PNTPort.StrongPNT.StrongPNT", r"(?<![\w.])dist_zero_right\b", "_root_.dist_zero_right"),
    # Two modules declare DirichletZF.log_Bt_mono (module-private in the original); one file needs distinct names.
    ("LeanLab.PNTPort.DirichletZF.LogDerivStrip", r"(?<![\w.])log_Bt_mono\b", "log_Bt_mono_strip"),
]


# Lean/Mathlib 4.35 -> 4.33 renames, applied to every module for --target 433: (pattern, replacement).
RENAMES_433 = [
    (r"(?<![\w.])ite_eq_right\b(?!_)", "if_neg"),
    (r"(?<![\w.])ite_eq_left\b(?!_)", "if_pos"),
    (r"(?<![\w.])dite_eq_left\b(?!_)", "dif_pos"),
    (r"(?<![\w.])dite_eq_right\b(?!_)", "dif_neg"),
    (r"\bprod_le_prod₀", "prod_le_prod"),
    # 4.33's WithTop.mul_lt_top leaves goals over WithTop ℝ≥0 that the ENNReal rewrites below do not match.
    (r"\bWithTop\.mul_lt_top\b", "ENNReal.mul_lt_top"),
    (r"\bWithTop\.lt_top_iff_ne_top\b", "lt_top_iff_ne_top"),
    # 4.35 states logDeriv_mul/div/prod for f * g, f / g, ∏ f (4.33 has only the pointwise forms, now logDeriv_fun_*).
    (r"\blogDeriv_mul\b", "logDeriv_mul_pi"),
    (r"\blogDeriv_div\b", "logDeriv_div_pi"),
    (r"\blogDeriv_prod\b", "logDeriv_prod_pi"),
    (r"\blogDeriv_fun_prod\b", "logDeriv_prod"),
    (r"\blogDeriv_fun_mul\b", "logDeriv_mul"),
    (r"\blogDeriv_fun_div\b", "logDeriv_div"),
]
# Module-specific 4.33 fixes on the generated text: (module, old, new).
COMPAT_433 = """section
variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

theorem logDeriv_mul_pi {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (f * g) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg

theorem logDeriv_div_pi {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (f / g) x = logDeriv f x - logDeriv g x :=
  logDeriv_div x hf hg hdf hdg

theorem logDeriv_prod_pi {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜}
    (hf : ∀ i ∈ s, f i x ≠ 0) (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (∏ i ∈ s, f i) x = ∑ i ∈ s, logDeriv (f i) x := by
  rw [Finset.prod_fn]
  exact logDeriv_prod hf hd
end"""

DROP_433 = [("Erdos456Work.Sieve", "Erdos456.p"), ("Erdos456Work.Sieve", "Erdos456.m")]
BASE_IMPORT = {"435": "import Mathlib\n", "433": "import FormalConjectures.ErdosProblems.«456»\n"}

PATCHES_433 = [
    ("LeanLab.PNTPort.DirichletZF.SiegelG",
     "      convert this using 1\n      · funext x; simp\n      · push_cast; ring\n",
     "      convert this using 1 <;> first | rfl | (funext x; simp) | (push_cast; ring)\n"),
    ("LeanLab.PNTPort.StrongPNT.StrongPNT", "      · convert h_eq.self_of_nhds using 1\n",
     "      · convert h_eq.self_of_nhds using 1\n        try rfl\n"),
    ("LeanLab.PNTPort.DirichletZF.ZeroFreeReal",
     "  convert h2 using 1\n  · rfl\n  · show _ = -((p : ℂ) ^ (-s) * Complex.log p * -1); ring",
     "  convert h2 using 1 <;> first | rfl | (show _ = -((p : ℂ) ^ (-s) * Complex.log p * -1); ring)"),
    ("LeanLab.PNTPort.PsiChi.SmoothedDirichlet", "  convert h using 1\n  dsimp [SmoothedSum, VerticalIntegral', VerticalIntegral]",
     "  convert h using 1\n  case e'_3 => simp only [Pi.mul_apply]\n  dsimp [SmoothedSum, VerticalIntegral', VerticalIntegral]"),
    ("LeanLab.PNTPort.BV.Hyperbolic", "        ext t; rw [Finset.sum_apply]\n",
     "        all_goals first | rfl | (ext t; rw [Finset.sum_apply])\n"),
    # 4.35's prod_le_prod₀ resolved to the ordered-monoid lemma here (one hypothesis, on ℕ).
    ("LeanLab.PNTPort.BV.Helpers", "Finset.prod_le_prod fun p hp", "Finset.prod_le_prod' fun p hp"),
    # convert leaves an extra instance goal (instPreorder.toLE = instLE) on 4.33.
    ("LeanLab.PNTPort.LargeSieve.Basic", "    convert h using 2\n    simp only [ht]\n    push_cast\n    ring\n",
     "    convert h using 2 <;> (try rfl) <;> (try simp only [ht]) <;> push_cast <;> ring\n"),
    ("LeanLab.PNTPort.StrongPNT.MellinCalculus",
     "  convert (hasMellin_one_Ioc h).right\n  congr\n",
     "  convert (hasMellin_one_Ioc h).right\n  congr\n  simp [Set.indicator_apply]\n"),
]


def port433(mod, body):
    for pat, rep in RENAMES_433:
        body = re.sub(pat, rep, body)
    for m, old, new in PATCHES_433:
        if m == mod:
            if body.count(old) != 1:
                sys.exit(f"4.33 patch for {mod} does not apply: {old[:60]}")
            body = body.replace(old, new)
    return body


def patched(mod, src):
    for m, pat, rep in REGEX_PATCHES:
        if m == mod:
            src, n = re.subn(pat, rep, src)
            if not n:
                sys.exit(f"regex patch for {mod} does not apply: {pat}")
    return src


def patched_output(mod, body):
    """Line-changing fixes go on the generated text, so source line numbers stay aligned with deps.tsv."""
    for m, old, new in PATCHES:
        if m == mod:
            if body.count(old) != 1:
                sys.exit(f"patch for {mod} does not apply: {old[:60]}")
            body = body.replace(old, new)
    return body


def strip_comments(src):
    """Remove comments (keeping newlines, so line numbers are unchanged)."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            i = j
            continue
        if src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1; j += 2
                elif src.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append("\n" * src.count("\n", i, j))
            i = j
            continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def first_word(line):
    """The command keyword of a column-0 line, after modifiers and attributes."""
    s = line
    while True:
        s = s.lstrip()
        if s.startswith("@["):
            depth, j = 0, 0
            for j, ch in enumerate(s):
                if ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        break
            s = s[j + 1:]
            continue
        m = re.match(r"([A-Za-z_#][\w.#]*)", s)
        if not m:
            return s[:1]
        w = m.group(1)
        if w in MODIFIERS:
            s = s[len(w):]
            continue
        return w


def is_command_start(line):
    if not line or line[0] in " \t\n":
        return False
    w = first_word(line)
    return (w in DECL_KW or w in SCOPE_KW or w.startswith("#") or line.startswith("@[") or
            w in {"open", "variable", "universe", "set_option", "attribute", "notation", "notation3", "omit",
                  "include", "export", "suppress_compilation", "deriving", "module", "import", "meta", "macro",
                  "syntax", "elab", "elab_rules", "macro_rules", "local", "scoped", "infix", "infixl", "infixr",
                  "prefix", "postfix", "initialize", "run_cmd", "assert_not_exists"})


def chunks_of(lines):
    """Split into top-level commands. A `set_option … in` or attribute-only line joins the next command."""
    starts = [i for i, l in enumerate(lines) if is_command_start(l)]
    res, pending = [], None
    for k, s in enumerate(starts):
        e = starts[k + 1] if k + 1 < len(starts) else len(lines)
        line = lines[s]
        joins = (re.match(r"(set_option|open|omit|include|variable)\b.*\s+in\s*$", line.strip()) or
                 re.fullmatch(r"(@\[[^\]]*\]\s*)+", line.strip()))
        if pending is None:
            pending = s
        if joins and not any(x.strip() for x in lines[s + 1:e]):
            continue
        res.append((pending, e))
        pending = None
    if pending is not None:
        res.append((pending, len(lines)))
    head = (0, starts[0]) if starts and starts[0] > 0 else None
    return ([head] if head else []) + res


def filter_attrs(text, mod):
    """Keep only `simp` inside @[...]; turn @[reducible] def into abbrev."""
    def repl(m):
        items = [x.strip() for x in m.group(1).split(",")]
        keep = [x for x in items if x in ("simp", "local simp")]
        dropped = [x for x in items if x not in ("simp", "local simp")]
        for x in dropped:
            if x not in ("expose",):
                warnings.append(f"{mod}: dropped attribute @[{x}]")
        return f"@[{', '.join(keep)}] " if keep else ""
    reducible = re.search(r"@\[[^\]]*\breducible\b[^\]]*\]", text)
    text = re.sub(r"@\[([^\]]*)\]\s*", repl, text)
    if reducible:
        text = re.sub(r"\bdef\b", "abbrev", text, count=1)
    return text


def notation_of(line):
    m = re.match(r"\s*(?:local\s+|scoped\s+)?notation3?\s*(?:\(name\s*:=\s*\w+\)\s*)?\"([^\"]+)\"\s*=>\s*(.+?)\s*$", line)
    return (m.group(1), m.group(2)) if m else None


def expand_arrow(text):
    """Mathlib's scoped `↗f` (LSeries.notation): fun n : ℕ ↦ (f n : ℂ), f an identifier or a parenthesised term."""
    out, i = [], 0
    while True:
        j = text.find("↗", i)
        if j < 0:
            out.append(text[i:]); break
        out.append(text[i:j])
        k = j + 1
        while k < len(text) and text[k] == " ":
            k += 1
        if k < len(text) and text[k] == "(":
            depth, e = 0, k
            while e < len(text):
                depth += {"(": 1, ")": -1}.get(text[e], 0)
                e += 1
                if depth == 0:
                    break
        else:
            m = re.match(rf"[{IDENT}.]+", text[k:])
            e = k + (m.end() if m else 0)
        arg = text[k:e]
        out.append(f"(fun oma_n : ℕ ↦ ({arg} oma_n : ℂ))")
        i = e
    return "".join(out)


def apply_notations(text, nots):
    if any(tok == "↗" for tok, _ in nots):
        text = expand_arrow(text)
        nots = [(t, e) for t, e in nots if t != "↗"]
    for tok, exp in sorted(nots, key=lambda x: -len(x[0])):
        rep = exp if re.fullmatch(r"[\w.']+", exp) else f"({exp})"
        pat = rf"(?<![{IDENT}.]){re.escape(tok)}(?![{IDENT}])(?!\.[{IDENT}])"
        text = re.sub(pat, lambda _m: rep, text)
    return text


def decl_name(text):
    m = re.search(r"\b(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|irreducible_def|opaque)\s+"
                  r"(?:\(priority\s*:=\s*\w+\)\s*)?([^\s:({\[⦃]+)", text)
    return m.group(1) if m else None


NS = {}
IDENT_RE = re.compile(r"[^\W\d][\w'!?₀-₉]*")
DOTTED_RE = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)+")


def parse(src):
    lines = [l.rstrip() for l in strip_comments(src).split("\n")]
    chunks = []
    nss = []
    for (s, e) in chunks_of(lines):
        st = lines[s].strip()
        mm = re.match(r"namespace\s+(\S+)\s*$", st)
        if mm:
            nss.append(mm.group(1))
        elif re.match(r"(?:@\[expose\]\s*)?(?:public\s+)?(?:noncomputable\s+)?section\b", st):
            nss.append(None)
        elif re.match(r"end\b", st) and nss:
            nss.pop()
        NS[(id(lines), s)] = ".".join(x for x in nss if x)
        text = "\n".join(lines[s:e])
        k = s
        while k < e - 1 and (re.match(r"(set_option|open|omit|include|variable)\b.*\s+in\s*$", lines[k].strip())
                             or re.fullmatch(r"(@\[[^\]]*\]\s*)+", lines[k].strip()) or not lines[k].strip()):
            k += 1
        w = first_word(lines[k]) if lines[k] else ""
        chunks.append((s, e, w, decl_name(text) if w in DECL_KW else None))
    return lines, chunks


def transform(mod, lines, chunks, kept, target, uid):
    out = []
    stack = []  # entries: [kind, name, notations(list), options(dict)]
    top = [None, None, [], {}]

    def active_notations():
        res = list(top[2])
        for e in stack:
            res += e[2]
        return res

    def active_options():
        d = dict(top[3])
        for e in stack:
            d.update(e[3])
        return d

    def cur():
        return stack[-1] if stack else top

    for (s, e, _w, _n) in chunks:
        text = "\n".join(lines[s:e]).rstrip()
        if not text.strip():
            continue
        first = lines[s]
        w = _w
        stripped = first.strip()
        # module system and imports
        if w in ("module", "import", "meta") or re.match(r"(public\s+)?(meta\s+)?import\b", stripped):
            continue
        if w.startswith("#") or w == "assert_not_exists":
            continue
        # scopes
        if w in ("namespace", "section", "end") and "\n" not in text.strip():
            if w == "namespace":
                name = stripped.split()[-1]
                stack.append(["namespace", name, [], {}])
                out.append(f"namespace {name}")
            elif w == "section":
                m = re.match(r"(?:@\[expose\]\s*)?(?:public\s+)?(noncomputable\s+)?section\s*(\S*)", stripped)
                nc, name = (m.group(1) or ""), m.group(2)
                stack.append(["section", name, [], {}])
                out.append(f"{nc}section {name}".rstrip())
            else:
                name = stripped.split()[1] if len(stripped.split()) > 1 else ""
                if not stack:
                    warnings.append(f"{mod}: unmatched end {name}")
                    continue
                stack.pop()
                out.append(f"end {name}".rstrip())
            continue
        if w == "mutual":
            warnings.append(f"{mod}: mutual block kept verbatim at line {s + 1}")
        # notation
        if w in ("notation", "notation3", "local", "scoped") and re.match(r"\s*(local\s+|scoped\s+)?notation", first):
            nt = notation_of(text)
            if not nt:
                warnings.append(f"{mod}: unparsed notation at line {s + 1}: {stripped[:80]}")
                continue
            cur()[2].append(nt)
            continue
        # options
        m = re.match(r"set_option\s+(\S+)\s+(\S+)\s*$", text.strip())
        if w == "set_option" and m:
            name, val = m.group(1), m.group(2)
            if name in DROP_OPTIONS or name.startswith("linter."):
                continue
            if name in V435_ONLY_OPTIONS and target == "433":
                continue
            cur()[3][name] = val
            continue
        # attributes
        if w == "attribute":
            if re.match(r"attribute\s+\[local instance\]\s+Classical\.propDecidable\s*$", stripped):
                uid[0] += 1
                out.append(f"local instance oma_propDecidable_{uid[0]} (p : Prop) : Decidable p := "
                           f"Classical.propDecidable p")
            else:
                warnings.append(f"{mod}: dropped `{stripped[:80]}`")
            continue
        if w == "open" and "LSeries.notation" in text and not re.search(r"\bin\s*$", text.split("\n")[0]):
            cur()[2].extend([("↗", "↗"), ("L", "LSeries"), ("δ", "LSeries.delta")])
            text = re.sub(r"\s*\bLSeries\.notation\b", "", text)
            if re.fullmatch(r"\s*open\s+scoped\s*", text):
                continue
        if w in ("macro", "syntax", "elab", "elab_rules", "macro_rules", "infix", "infixl", "infixr", "prefix",
                 "postfix", "initialize", "run_cmd"):
            warnings.append(f"{mod}: dropped `{w}` command at line {s + 1}")
            continue
        # declarations
        if w in DECL_KW:
            if w == "example":
                continue
            if s not in kept:
                continue
        text = re.sub(r"(?m)^(\s*(?:@\[[^\]]*\]\s*)*)public\s+", r"\1", text)
        text = filter_attrs(text, mod)
        text = apply_notations(text, active_notations())
        if w in DECL_KW:
            opts = active_options()
            prefix = ""
            for name, val in opts.items():
                if name in KEEP_OPTIONS and not re.search(rf"set_option\s+{re.escape(name)}\b", text):
                    prefix += f"set_option {name} {val} in\n"
                elif name in V435_ONLY_OPTIONS and not re.search(rf"set_option\s+{re.escape(name)}\b", text):
                    prefix += f"set_option {name} {val} in\n"
            text = prefix + text
        if target == "433":
            text = re.sub(r"(?m)^\s*set_option\s+backward\.isDefEq\.respectTransparency\s+\S+\s+in\s*\n", "", text)
        out.append(text)
    for kind, name, _, _ in reversed(stack):
        out.append(f"end {name}".rstrip())
    body = "\n".join(out)
    body = re.sub(r"\n{3,}", "\n\n", body).strip("\n")
    return body


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--deps", required=True)
    ap.add_argument("--leanlab", required=True)
    ap.add_argument("--ours", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--target", choices=["435", "433"], default="435")
    ap.add_argument("--keep-all", default="", help="comma-separated modules kept whole (no declaration trimming)")
    a = ap.parse_args()

    ranges = collections.defaultdict(list)
    for l in open(a.deps):
        m, _, lo, hi = l.rstrip("\n").split("\t")
        if int(lo):
            ranges[m].append((int(lo), int(hi)))
    mods = sorted(ranges)

    def path(m):
        root = a.leanlab if m.startswith("LeanLab") else a.ours
        return os.path.join(root, m.replace(".", "/") + ".lean")

    def exists(m):
        return os.path.exists(path(m))

    imports, todo = {}, list(ranges)
    while todo:
        m = todo.pop()
        if m in imports:
            continue
        deps = re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", open(path(m)).read(), re.M)
        imports[m] = [d for d in deps if (d.startswith("LeanLab") or d.startswith("Erdos456Work")) and exists(d)]
        todo += imports[m]

    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in imports[m]:
            visit(d)
        order.append(m)

    for m in sorted(imports):
        visit(m)

    keep_all = set(x for x in a.keep_all.split(",") if x)
    parsed = {m: parse(patched(m, open(path(m)).read())) for m in order}
    reach = {}
    for m in order:
        r = {m}
        for d in imports[m]:
            r |= reach[d]
        reach[m] = r
    by_name = collections.defaultdict(list)
    kept = {m: set() for m in order}
    work = []
    for m in order:
        lines, chunks = parsed[m]
        for (s, e, w, nm) in chunks:
            if w not in DECL_KW or w == "example":
                continue
            if nm:
                ns = NS[(id(lines), s)]
                full = (ns + "." + nm) if ns else nm
                by_name[full.split(".")[-1]].append((m, s, ns, full))
            fullname = (NS[(id(lines), s)] + "." + nm).lstrip(".") if nm else None
            if m in keep_all or (w == "instance" and m in ranges) or (m, fullname) in FORCE_KEEP or any(lo <= e and hi >= s + 1 for lo, hi in ranges.get(m, ())):
                kept[m].add(s); work.append((m, s))
    extra = 0
    pulled = []
    while work:
        m, s = work.pop()
        lines, chunks = parsed[m]
        e = next(c[1] for c in chunks if c[0] == s)
        text = "\n".join(lines[s:e])
        my_ns = NS[(id(lines), s)]
        dotted = set(DOTTED_RE.findall(text))
        fields = set(re.findall(r"\.([^\W\d][\w'!?₀-₉]*)", text))
        toks = set(IDENT_RE.findall(text))

        def refers(m2, ns2, full):
            short = full.split(".")[-1]
            parts = full.split(".")
            if len(parts) == 1:
                return m2 == m or len(short) >= 3
            if any(".".join(parts[i:]) in dotted for i in range(len(parts) - 1)):
                return True
            if short in fields and m2 == m:
                return True
            if (m2, full) in FORCE_KEEP:
                return True
            return (my_ns == ns2 or my_ns.startswith(ns2 + ".")) and short in toks

        for tok in toks:
            cands = [(m2, s2) for (m2, s2, ns2, full) in by_name.get(tok, ())
                     if m2 in reach[m] and refers(m2, ns2, full)]
            if any(s2 in kept[m2] for (m2, s2) in cands):
                continue
            same = [c for c in cands if c[0] == m]
            for (m2, s2) in (same or cands):
                if s2 not in kept[m2]:
                    kept[m2].add(s2); work.append((m2, s2)); extra += 1
                    pulled.append(f"{m2}:{s2 + 1} {tok}  <- {m}:{s + 1}")
    print(f"textual closure kept {extra} extra declarations")
    open(os.path.join(a.out, "pulled.txt"), "w").write("\n".join(pulled) + "\n")
    if a.target == "433":
        # The submission imports the formal-conjectures problem file, which already defines these (verbatim copies).
        for mod, full in DROP_433:
            lines, chunks = parsed[mod]
            for (s0, e0, w0, nm0) in chunks:
                if nm0 and ((NS[(id(lines), s0)] + "." + nm0).lstrip(".") == full):
                    kept[mod].discard(s0)
    emitted = [m for m in order if kept[m]]
    if a.target == "433":
        cdst = os.path.join(a.out, "Flat", "Compat433.lean")
        os.makedirs(os.path.dirname(cdst), exist_ok=True)
        ctext = BASE_IMPORT["433"] + "\n" + COMPAT_433 + "\n"
        if not os.path.exists(cdst) or open(cdst).read() != ctext:
            open(cdst, "w").write(ctext)
    uid = [0]
    total = 0
    for m in emitted:
        lines, chunks = parsed[m]
        body = patched_output(m, transform(m, lines, chunks, kept[m], a.target, uid))
        if a.target == "433":
            body = port433(m, body)
        dst = os.path.join(a.out, "Flat", m.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        head = BASE_IMPORT[a.target] + ("import Flat.Compat433\n" if a.target == "433" else "") + \
            "".join(f"import Flat.{d}\n" for d in emitted if d != m and d in reach[m])
        text = head + "\nsection\n\n" + body + "\n\nend\n"
        total += len(("section\n\n" + body + "\n\nend\n").encode())
        old = open(dst).read() if os.path.exists(dst) else None
        if old != text:
            open(dst, "w").write(text)
    open(os.path.join(a.out, "order.txt"), "w").write("\n".join((["Compat433"] if a.target == "433" else []) + emitted) + "\n")
    print(f"{len(emitted)} of {len(order)} modules, flattened body {total / 1024:.0f} KiB")
    for w in warnings:
        print("WARN", w)


if __name__ == "__main__":
    main()
