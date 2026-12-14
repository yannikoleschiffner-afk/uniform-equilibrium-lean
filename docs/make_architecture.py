"""Draw the module structure of the library UniformEquilibrium.

Run from anywhere with Python 3.11 or later; only the standard library is used:

    python docs/make_architecture.py

The script reads the import lines and line counts of every .lean file under
lean/ and of uniform-equilibrium/Statement.lean, and writes
docs/figures/architecture-light.svg and docs/figures/architecture-dark.svg.

Grouping. The 241 modules in lean/UniformEquilibrium are too many to draw one
by one, so they are drawn in groups, one per section of the paper. A group
starts from the modules that Table 1 of the paper (and the table in README.md)
lists for that section. Section 7 is split in two, because its
index modules come early in the import order and its allocation module late;
without the split the groups could not be ordered. Every other module joins
the earliest group, in a fixed order compatible with the imports, whose listed
modules import it directly or indirectly. This rule makes every import between
two groups point forward, so the groups form an acyclic graph. The one module
that no listed module imports joins the group of its last import.

Drawing. Boxes are placed in layers by the longest path from the top. An arrow
from one box to another means that a module of the second imports a module of
the first; arrows implied by a longer path are omitted (transitive reduction).
Each box shows its number of modules and lines. Lines are counted as in
`wc -l`. Section numbers and titles are those of the version of the paper
submitted to SSRN on 12 December 2026, except that Section 1 (Introduction) is
labelled by its content and the two parts of Section 7 ("Index allocations and
the choice of components") by theirs.
"""
from __future__ import annotations

import graphlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
STATEMENT = ROOT / "uniform-equilibrium" / "Statement.lean"
OUT = ROOT / "docs" / "figures"

# Same pattern as uniform-equilibrium/verify-lean.py.
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)

# (key, section, short title, modules listed in Table 1 of the paper)
GROUPS = [
    ("1", "1", "Model and statement", "Game Abel Reduction OnePlan ArticleTarget"),
    ("2", "2", "Punishments and recurrent play", "VariationCrossings VariationPunishment OccupationSafe"),
    ("3", "3", "A potential on continuation payoffs",
     "Detection OfferJoin Cost CostRecursion SmoothedCost Foundation"),
    ("4", "4", "Departures from a set of states", "Correction Direction MinimalExit"),
    ("5", "5", "Geometry of the continuation sets", "Landscape MorseGeneric MorseLevels MorseContinuation"),
    ("6", "6", "Ordinary equilibria at a binary merger", "NoLottery SaddleExclusion Rectangles"),
    ("7a", "7", "Equilibrium index", "Index IndexProduct Switching"),
    ("7b", "7", "Index allocations", "AllocationGlobal"),
    ("8", "8", "Persistence of deterministic rows",
     "TopGuardianOccupation TopGuardianPairing TopGuardianIntegration"),
    ("9", "9", "Weighted tests for exits", "NestedAccount NestedTest NestedTransfer NestedNormalize"),
    ("10", "10", "Continuation of the weighted tests", "NestedMatch NestedForward NestedLimit NestedAscent"),
    ("11", "11", "Weighted obstructions at a birth", "NestedBirth NestedBirthUpper"),
    ("12", "12", "Counting equilibria at a merger", "IndexSaddleCount NestedIncomingLift NestedIncomingCount"),
    ("13", "13", "From weighted scores to an occupation",
     "TopAggregate TopOccupation TopBottom TopTests TopCertificate"),
    ("14", "14", "Proof of Theorem 1.1", "NestedIncomingDescent Existence"),
]
MAIN_GROUP = "14"
LIB = "UniformEquilibrium"
REUSED = "QuittingGames"

THEMES = {
    "light": dict(text="#1f2328", muted="#59636e", fill="#ffffff", stroke="#d1d9e0",
                  edge="#8c959f", accent="#0969da", accent_fill="#ddf4ff", band="#f6f8fa"),
    "dark": dict(text="#f0f6fc", muted="#9198a1", fill="#151b23", stroke="#3d444d",
                 edge="#656c76", accent="#4493f8", accent_fill="#0d2240", band="#151b23"),
}
SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans', Helvetica, Arial, sans-serif"
MONO = "ui-monospace, SFMono-Regular, 'SF Mono', Menlo, Consolas, 'Liberation Mono', monospace"


# ----------------------------------------------------------------------------- sources

def read_sources():
    """Map each module name to (line count, local imports, external imports)."""
    files = [p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts]
    modules = {}
    for path in sorted(files):
        name = ".".join(path.relative_to(LEAN).with_suffix("").parts)
        text = path.read_text(encoding="utf-8")
        modules[name] = [text.count("\n"), IMPORT.findall(text)]
    text = STATEMENT.read_text(encoding="utf-8")
    modules["Statement"] = [text.count("\n"), IMPORT.findall(text)]
    for entry in modules.values():
        imports = entry[1]
        entry[1] = [m for m in imports if m in modules]
        entry.append(sorted({m.split(".")[0] for m in imports if m not in modules}))
    return modules


def closure(modules, start):
    seen, todo = set(), [start]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(modules[m][1])
    return seen


def check_readme_table():
    """The listed modules must agree with the table in README.md."""
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\|\s*(\d+)\s*\|((?:\s*`\w+`,?)+)\s*\|\s*$", readme, re.M)
    if not rows:
        return
    table = {s: set(re.findall(r"`(\w+)`", cells)) for s, cells in rows}
    ours = {}
    for _, section, _, listed in GROUPS:
        ours.setdefault(section, set()).update(listed.split())
    if table != ours:
        raise SystemExit("The listed modules differ from the table in README.md")


# ----------------------------------------------------------------------------- grouping

def longest_path_layers(nodes, edges):
    preds = {n: set() for n in nodes}
    for a, b in edges:
        preds[b].add(a)
    layer = {}
    for n in graphlib.TopologicalSorter(preds).static_order():
        layer[n] = max((layer[p] + 1 for p in preds[n]), default=0)
    return layer


def group_modules(modules):
    lib = {m for m in modules if m.startswith(LIB + ".")}
    listed = {}
    for key, _, _, names in GROUPS:
        for n in names.split():
            listed[f"{LIB}.{n}"] = key
    missing = set(listed) - lib
    if missing:
        raise SystemExit(f"Listed modules not found: {sorted(missing)}")

    below = {m: closure(modules, m) - {m} for m in lib}  # modules that m imports
    keys = [g[0] for g in GROUPS]
    order_index = {k: i for i, k in enumerate(keys)}

    # Order the groups by the imports among their listed modules.
    anchor_edges = {(listed[a], listed[b]) for a in listed for b in listed
                    if listed[a] != listed[b] and a in below[b]}
    layer = longest_path_layers(keys, anchor_edges)  # raises CycleError if not ordered
    order = sorted(keys, key=lambda k: (layer[k], order_index[k]))
    rank = {k: i for i, k in enumerate(order)}

    group = dict(listed)
    for m in lib - set(listed):
        users = [listed[a] for a in listed if m in below[a]]
        if users:
            group[m] = min(users, key=rank.get)
    for m in sorted(lib - set(group)):
        imports = [group[i] for i in modules[m][1] if i in group]
        group[m] = max(imports, key=rank.get)

    edges = set()
    for m in lib:
        for i in modules[m][1]:
            if i in group and group[i] != group[m]:
                edges.add((group[i], group[m]))
    for a, b in edges:
        if rank[a] > rank[b]:
            raise SystemExit(f"Backward import between groups {a} and {b}")
    return group, edges, order


def transitive_reduction(nodes, edges):
    succ = {n: {b for a, b in edges if a == n} for n in nodes}

    def reachable(start, avoid_edge):
        seen, todo = set(), [start]
        while todo:
            n = todo.pop()
            for s in succ[n]:
                if (n, s) != avoid_edge and s not in seen:
                    seen.add(s)
                    todo.append(s)
        return seen

    return {(a, b) for a, b in edges if b not in reachable(a, (a, b))}


# ----------------------------------------------------------------------------- layout

W, H, H_MAIN, GAP_X, GAP_Y, MARGIN = 344, 44, 60, 30, 28, 8


def text_width(s, size, mono=False):
    """Generous estimate of rendered width for common sans-serif and monospace fonts."""
    if mono:
        return 0.62 * len(s) * size
    narrow, wide = set("fijlrt.,:;·'| "), set("mwMWQGOD§")
    w = sum(0.32 if c in narrow else 0.86 if c in wide else 0.6 if c.isupper() else 0.54 for c in s)
    return w * size


def layout(nodes, edges, size):
    """Assign (x, y) centres; external libraries go to the right of their layer."""
    layer = longest_path_layers(list(nodes), edges)
    # Pull sources without predecessors (the reused library) down next to their first use.
    for n in nodes:
        if nodes[n]["kind"] == "reused":
            layer[n] = min(layer[b] for a, b in edges if a == n) - 1
    rows = {}
    for n, l in layer.items():
        rows.setdefault(l, []).append(n)
    pos = {}
    y = MARGIN + size["band"] + GAP_Y if size["band"] else MARGIN
    slot = (W + GAP_X) / 2
    for l in sorted(rows):
        row = rows[l]

        def bary(n):
            xs = [pos[a][0] for a, b in edges if b == n and a in pos]
            return sum(xs) / len(xs) if xs else 0.0

        row.sort(key=lambda n: (nodes[n]["kind"] == "reused", bary(n), nodes[n]["order"]))
        height = max(nodes[n]["h"] for n in row)
        if len(row) == 1:
            x = max(-slot, min(slot, bary(row[0])))
            xs = [x]
        else:
            xs = [(i - (len(row) - 1) / 2) * 2 * slot for i in range(len(row))]
        for n, x in zip(row, xs):
            pos[n] = (x, y + height / 2)
        y += height + GAP_Y
    return pos, y - GAP_Y + MARGIN


# ----------------------------------------------------------------------------- drawing

def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def render(nodes, edges, theme, band_label):
    c = THEMES[theme]
    size = {"band": 30}
    pos, height = layout(nodes, edges, size)
    xs = [x for x, _ in pos.values()]
    left = min(xs) - W / 2 - MARGIN
    width = max(xs) + W / 2 + MARGIN - left
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{left:.0f} 0 {width:.0f} {height:.0f}" '
        f'width="{width:.0f}" height="{height:.0f}" role="img" '
        f'aria-label="Module structure of the Lean library UniformEquilibrium, grouped by section of the paper">',
        '<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" '
        f'orient="auto-start-reverse"><path d="M 0 1 L 9 5 L 0 9 z" fill="{c["edge"]}"/></marker></defs>',
        f'<g font-family="{SANS}" text-anchor="middle">',
    ]
    # Mathlib band across the top.
    bx, bw = min(xs) - W / 2, max(xs) - min(xs) + W
    out.append(f'<rect x="{bx:.1f}" y="{MARGIN}" width="{bw:.1f}" height="{size["band"]}" rx="6" '
               f'fill="{c["band"]}" stroke="{c["stroke"]}" stroke-dasharray="3 3"/>')
    out.append(f'<text x="{bx + bw / 2:.1f}" y="{MARGIN + size["band"] / 2 + 4.5:.1f}" font-size="12.5" '
               f'fill="{c["muted"]}">{esc(band_label)}</text>')
    # Edges first, so that boxes cover their ends.
    for a, b in sorted(edges, key=lambda e: (nodes[e[0]]["order"], nodes[e[1]]["order"])):
        (x1, y1), (x2, y2) = pos[a], pos[b]
        # Leave and enter on the side facing the other box, to keep diagonals short.
        shift = max(-0.3 * W, min(0.3 * W, 0.35 * (x2 - x1)))
        x1, x2 = x1 + shift, x2 - shift
        y1 += nodes[a]["h"] / 2
        y2 -= nodes[b]["h"] / 2 + 1.5
        mid = (y1 + y2) / 2
        dash = ' stroke-dasharray="4 3"' if nodes[a]["kind"] == "reused" else ""
        out.append(f'<path d="M {x1:.1f} {y1:.1f} C {x1:.1f} {mid:.1f} {x2:.1f} {mid:.1f} {x2:.1f} {y2:.1f}" '
                   f'fill="none" stroke="{c["edge"]}" stroke-width="1.3"{dash} marker-end="url(#arrow)"/>')
    for n, node in nodes.items():
        x, y = pos[n]
        h = node["h"]
        kind = node["kind"]
        fill = c["accent_fill"] if kind == "main" else c["fill"]
        stroke = c["accent"] if kind in ("main", "statement") else c["stroke"]
        sw = 1.6 if kind in ("main", "statement") else 1
        dash = ' stroke-dasharray="5 3"' if kind == "reused" else ""
        out.append(f'<rect x="{x - W / 2:.1f}" y="{y - h / 2:.1f}" width="{W}" height="{h}" rx="7" '
                   f'fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{dash}/>')
        lines = node["lines"]
        top = y - h / 2 + (12.5 if len(lines) == 3 else 14)
        for i, (text, style) in enumerate(lines):
            size_px, colour, family, weight = {
                "title": (14, c["text"], None, "600"),
                "count": (12, c["muted"], None, None),
                "code": (12, c["accent"], MONO, None),
            }[style]
            if text_width(text, size_px, family == MONO) > W - 20:
                raise SystemExit(f"Label too wide for its box: {text!r}")
            attrs = f'font-size="{size_px}" fill="{colour}"'
            if family:
                attrs += f' font-family="{family}"'
            if weight:
                attrs += f' font-weight="{weight}"'
            out.append(f'<text x="{x:.1f}" y="{top + 4.5 + i * 17:.1f}" {attrs}>{esc(text)}</text>')
    out.append("</g></svg>")
    return "\n".join(out) + "\n"


def count_line(modules_n, lines_n):
    return f"{modules_n} module{'s' if modules_n != 1 else ''} · {lines_n:,} lines"


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    modules = read_sources()
    check_readme_table()
    lib = sorted(m for m in modules if m.startswith(LIB + "."))
    used = closure(modules, LIB)
    reused = sorted(m for m in used if m.startswith(REUSED + "."))
    reused_all = sorted(m for m in modules if m == REUSED or m.startswith(REUSED + "."))
    group, edges, order = group_modules(modules)

    nodes = {}
    for key, section, title, _ in GROUPS:
        members = [m for m in lib if group[m] == key]
        n_lines = sum(modules[m][0] for m in members)
        lines = [(f"§{section} {title}", "title"), (count_line(len(members), n_lines), "count")]
        kind = "group"
        if key == MAIN_GROUP:
            kind = "main"
            lines.append(("UE.main · UE.Game.uniform_equilibrium", "code"))
        nodes[key] = dict(kind=kind, lines=lines, order=order.index(key), members=members,
                          lines_total=n_lines, h=H_MAIN if kind == "main" else H)
    reused_total = sum(1 for m in modules if m.startswith(REUSED + "."))
    reused_lines = sum(modules[m][0] for m in reused)
    nodes[REUSED] = dict(kind="reused", order=-1, h=H, members=reused, lines_total=reused_lines, lines=[
        (f"{REUSED}, reused unchanged", "title"),
        (f"{len(reused)} of its {reused_total} modules · {reused_lines:,} lines · degree theory", "count")])
    nodes["Statement"] = dict(kind="statement", order=len(GROUPS), h=H_MAIN, members=["Statement"],
                              lines_total=modules["Statement"][0], lines=[
        ("uniform-equilibrium/Statement.lean", "title"),
        (f"Theorem 1.1 with finite tables · {modules['Statement'][0]} lines", "count"),
        ("Paper.uniform", "code")])

    reused_edges = {(REUSED, group[m]) for m in lib for i in modules[m][1] if i in reused}
    all_edges = edges | reused_edges | {(MAIN_GROUP, "Statement")}
    shown = transitive_reduction(list(nodes), all_edges)

    externals = sorted({e for m in used | {"Statement"} for e in modules[m][2]})
    band = " and ".join(externals) if externals else ""
    OUT.mkdir(parents=True, exist_ok=True)
    for theme in THEMES:
        (OUT / f"architecture-{theme}.svg").write_text(
            render(nodes, shown, theme, f"{band} (external, pinned in lean/lake-manifest.json)"),
            encoding="utf-8", newline="\n")

    total = sum(modules[m][0] for m in lib)
    print(f"{LIB}: {len(lib)} modules, {total:,} lines (root file {LIB}.lean: {modules[LIB][0]} lines)")
    print(f"Import closure of {LIB}.lean: {len(used)} files "
          f"({len(used & set(lib))} {LIB}, {len(reused)} {REUSED}, root)")
    print(f"{REUSED}: {len(reused_all)} files, {sum(modules[m][0] for m in reused_all):,} lines in the "
          f"repository; {len(reused)} used, {reused_lines:,} lines")
    print(f"Statement.lean: {modules['Statement'][0]} lines. External imports: {', '.join(externals)}")
    print(f"Group imports: {len(all_edges)}; drawn after transitive reduction: {len(shown)}")
    titles = {g[0]: g[2] for g in GROUPS}
    for key in order:
        node = nodes[key]
        print(f"  {key:<3} {len(node['members']):>3} modules {node['lines_total']:>6,} lines  {titles[key]}")
    assert sum(len(nodes[k]["members"]) for k in order) == len(lib)


if __name__ == "__main__":
    main()
