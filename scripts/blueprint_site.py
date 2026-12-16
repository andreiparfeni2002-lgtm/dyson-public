#!/usr/bin/env python3
"""Assemble the AI-written blueprint as a folder of web pages.

Run from the repository root after `leanblueprint web` and `leanblueprint pdf`:

    python3 scripts/blueprint_site.py site

The folder has the web blueprint under `blueprint/`, its pdf as `blueprint.pdf`, and an index.
The inputs are checked before anything is written. An existing destination is replaced only if
it is empty or was written by this script, which it recognizes by a marker file; the new folder
is built beside it and swapped in when complete. If the swap fails the previous folder is put
back, and a run that was interrupted during the swap is repaired by the next one. A missing pdf or graph is an error, unless
`--allow-missing` is passed, and then the index does not link to what is missing.
The following changes are made to the pages that `leanblueprint web` wrote:

* each "Lean" link is pointed at the declaration's line in the source on GitHub. The library has
  no API documentation to link to, and the repository is private, so the pages are not published
  anywhere: the links work for a reader who has access to the repository;
* the interactive graph identifies the AI-written blueprint in its heading;
* a static picture of the dependency graph is added, `blueprint/dep_graph_static.html`. The
  interactive graph needs the pages to be served over http (`python3 -m http.server` in the
  folder is enough); the static one also opens from a file.
"""
import html
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO = os.environ.get("GITHUB_REPOSITORY", "andreiparfeni2002-lgtm/dyson")
REF = os.environ.get("GITHUB_SHA", "main")
SOURCE = f"https://github.com/{REPO}"
INDEX = Path("blueprint/index.jsonl")
# A file with this name marks a folder as written by this script, and so as safe to replace.
MARKER = ".dyson-blueprint-site"

KEYWORDS = "def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque"
DECL = re.compile(rf"^(?:[a-z_]+\s+)*(?:{KEYWORDS})\s+([^\s:({{\[]+)")
NAMESPACE = re.compile(r"^namespace\s+(\S+)")
END = re.compile(r"^end\s+(\S+)")


def declarations_from_index() -> dict:
    """Map each declaration to its file and line, as Lean reports them."""
    found = {}
    for line in INDEX.read_text(encoding="utf-8").splitlines():
        if line.startswith("{"):
            e = json.loads(line)
            if e["line"]:
                found[e["name"]] = f"{e['module'].replace('.', '/')}.lean#L{e['line']}"
    return found


def declarations_from_source(root: Path) -> dict:
    """The same by reading the source, when the index has not been built. A heuristic."""
    found = {}
    for path in sorted(root.rglob("*.lean")):
        namespaces = []
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
            if m := NAMESPACE.match(line):
                namespaces.append(m.group(1))
            elif (m := END.match(line)) and namespaces and namespaces[-1] == m.group(1):
                namespaces.pop()
            elif m := DECL.match(line):
                name = m.group(1)
                if name.startswith("_root_."):
                    full = name[len("_root_."):]
                else:
                    full = ".".join(namespaces + [name])
                found.setdefault(full, f"{path.as_posix()}#L{number}")
    return found


INDEX_PAGE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Dyson: random matrix theory in Lean</title>
<style>body {{ font-family: system-ui, sans-serif; max-width: 40rem; margin: 3rem auto;
  padding: 0 1rem; line-height: 1.5; }} li {{ margin: 0.4rem 0; }}</style>
</head>
<body>
<h1>Dyson</h1>
<p>A Lean 4 library of definitions and core results of random matrix theory, in the style of
mathlib.</p>
<p><strong>The blueprint is AI-written.</strong> Andrei Alexandru Parfeni has reviewed
and verified its contents.</p>
<ul>
<li><a href="blueprint/index.html">Blueprint</a>: the definitions, statements and proofs, with
links to the Lean code</li>
<li><a href="blueprint/dep_graph_static.html">Dependency graph, as a picture</a>: what is
stated, what is proved, what is left</li>
<li><a href="blueprint/dep_graph_document.html">Dependency graph, interactive</a> (needs the
folder to be served over http)</li>
<li><a href="blueprint.pdf">Blueprint as a pdf</a></li>
<li><a href="{source}">Source on GitHub</a></li>
</ul>
</body>
</html>
"""

GRAPH_PAGE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Dyson: dependency graph</title>
<style>
body {{ font-family: system-ui, sans-serif; margin: 1rem; line-height: 1.4; }}
.legend span {{ display: inline-block; padding: 0.1rem 0.5rem; margin: 0.15rem 0.6rem 0.15rem 0;
  border: 2px solid green; }}
.graph {{ overflow: auto; border: 1px solid #ccc; margin-top: 1rem; }}
</style>
</head>
<body>
<h1>Dependency graph</h1>
<p>The <a href="index.html">AI-written blueprint</a> links each statement to Lean. An arrow from A to B
means that the Lean declaration of B uses that of A: in its statement (dashed) or in its proof
(solid). The arrows are computed from the Lean terms. Click a node to read the statement.</p>
<p class="legend">
<span style="background:#B0ECA3">definition</span>
<span style="background:#1CAC78; border-radius: 1rem">proved, with everything it depends on</span>
<span style="background:#9CEC8B; border-radius: 1rem">proved from statements that are not proved</span>
<span style="border-radius: 1rem">stated, not proved</span>
</p>
<div class="graph">
{svg}
</div>
</body>
</html>
"""


def static_graph(site: Path) -> bool:
    """Draw the dependency graph once with Graphviz, with a link on each node."""
    page = site / "blueprint" / "dep_graph_document.html"
    if not page.exists() or shutil.which("dot") is None:
        return False
    m = re.search(r"renderDot\(`(.*?)`\)", page.read_text(encoding="utf-8"), re.S)
    if not m:
        return False
    dot = m.group(1)
    where = {}
    for chapter in sorted((site / "blueprint").glob("*.html")):
        if chapter.name.startswith("dep_graph"):
            continue
        for anchor in re.findall(r'id="([^"]+)"', chapter.read_text(encoding="utf-8")):
            where.setdefault(anchor, chapter.name)

    def with_link(match):
        label = match.group(1)
        if label in where:
            return f'"{label}"\t[URL="{where[label]}#{label}", target="_top", '
        return match.group(0)

    dot = re.sub(r'"([^"]+)"\s*\[(?=color=)', with_link, dot)
    svg = subprocess.run(["dot", "-Tsvg"], input=dot, capture_output=True, text=True)
    if svg.returncode != 0 or "<svg" not in svg.stdout:
        return False
    body = svg.stdout[svg.stdout.index("<svg"):]
    (site / "blueprint" / "dep_graph_static.html").write_text(
        GRAPH_PAGE.format(svg=body), encoding="utf-8")
    return True


def fail(message: str) -> None:
    print(f"blueprint_site: {message}")
    sys.exit(1)


def previous_of(site: Path) -> Path:
    """Where the folder being replaced is set aside during the swap."""
    return site.with_name(site.name + ".previous")


def settle_previous(site: Path, aside: Path) -> None:
    """Deal with a folder that an earlier run set aside and did not remove.

    During the swap the previous folder is renamed to `aside`, the new one is moved in, and
    `aside` is removed. A run that stops between these steps leaves `aside` behind:

    * if the destination is missing, `aside` is the last good copy, and it is put back;
    * if the destination carries the marker, the new folder was moved in and `aside` is the
      older copy, which is removed;
    * anything else is not a state this script produces, and nothing is touched.
    """
    if not aside.exists():
        return
    if not aside.is_dir() or (any(aside.iterdir()) and not (aside / MARKER).exists()):
        fail(f"{aside} exists and was not written by this script; move it away yourself")
    if not site.exists():
        try:
            aside.rename(site)
        except OSError as error:
            fail(f"an earlier run left the last good copy in {aside}, and it could not be moved "
                 f"back to {site} ({error}); nothing was changed")
        print(f"note: an earlier run stopped half way; restored {site} from {aside}")
        return
    if not (site / MARKER).exists():
        fail(f"both {site} and {aside} exist, and {site} was not written by this script; "
             "cannot tell which is current, so nothing was changed")
    shutil.rmtree(aside)


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    partial = "--allow-missing" in sys.argv
    site = Path(args[0] if args else "site")
    web = Path("blueprint/web")
    pdf = Path("blueprint/print/print.pdf")
    decls = Path("blueprint/lean_decls")

    # 1. Check the inputs before anything is written or removed.
    if not (web / "index.html").exists():
        fail(f"{web}/index.html not found; run `leanblueprint web` first")
    if not decls.exists():
        fail(f"{decls} not found; run `leanblueprint web` first")
    if not pdf.exists() and not partial:
        fail(f"{pdf} not found; run `leanblueprint pdf` first, or pass --allow-missing")
    if shutil.which("dot") is None and not partial:
        fail("Graphviz (`dot`) not found; install it, or pass --allow-missing")

    # 2. Never replace a folder that this script did not write.
    if site.exists():
        if not site.is_dir():
            fail(f"{site} exists and is not a folder")
        if any(site.iterdir()) and not (site / MARKER).exists():
            fail(f"{site} exists and was not written by this script (no {MARKER} in it); "
                 "choose another destination or remove it yourself")

    # 3. An earlier run may have stopped in the middle of the swap of step 5. Settle that before
    #    anything else, so that the last good copy is never the one that gets removed.
    settle_previous(site, previous_of(site))

    # 4. Build next to the destination, and replace it only when the new folder is complete.
    staging = site.with_name(site.name + ".staging")
    if staging.exists():
        if not (staging / MARKER).exists():
            fail(f"{staging} exists and was not written by this script")
        shutil.rmtree(staging)
    staging.mkdir(parents=True)
    (staging / MARKER).write_text("Written by scripts/blueprint_site.py; safe to delete.\n",
                                  encoding="utf-8")

    shutil.copytree(web, staging / "blueprint")
    has_pdf = pdf.exists()
    if has_pdf:
        shutil.copy(pdf, staging / "blueprint.pdf")

    locations = declarations_from_index() if INDEX.exists() else declarations_from_source(
        Path("Dyson"))
    named = [n for n in decls.read_text(encoding="utf-8").split() if n]
    missing = [n for n in named if n not in locations]
    for name in missing:
        print(f"warning: no source location found for {name}")

    # the "Lean" links: from the address that plasTeX wrote to the line in the source
    link = re.compile(r'href="[^"]*/find/#doc/([^"]+)"')

    def to_source(match):
        name = html.unescape(match.group(1))
        if name in locations:
            return f'href="{SOURCE}/blob/{REF}/{locations[name]}"'
        return f'href="{SOURCE}/search?type=code&amp;q={name.split(".")[-1]}"'

    for page in (staging / "blueprint").glob("*.html"):
        text = page.read_text(encoding="utf-8")
        if page.name == "dep_graph_document.html":
            # The graph has its own heading instead of the document title from web.tex.
            text = text.replace('<h1 id="doc_title">Dependencies</h1>',
                                '<h1 id="doc_title">Dependencies in the AI-written blueprint</h1>')
        page.write_text(link.sub(to_source, text), encoding="utf-8")

    has_graph = static_graph(staging)
    if not has_graph and not partial:
        shutil.rmtree(staging)
        fail("the static dependency graph could not be drawn; nothing was replaced")
    has_interactive = (staging / "blueprint" / "dep_graph_document.html").exists()
    if not has_interactive and not partial:
        shutil.rmtree(staging)
        fail("blueprint/web has no dep_graph_document.html; nothing was replaced")

    # the index lists only what is there
    index = INDEX_PAGE.format(source=SOURCE)
    for present, target in ((has_pdf, "blueprint.pdf"),
                            (has_graph, "blueprint/dep_graph_static.html"),
                            (has_interactive, "blueprint/dep_graph_document.html")):
        if not present:
            index = re.sub(r"<li><a href=\"" + re.escape(target) + r"\">.*?</li>\n", "", index,
                           flags=re.S)
    (staging / "index.html").write_text(index, encoding="utf-8")

    # 5. Swap. The previous folder is set aside and removed only once the new one is in place,
    #    and is put back if the new one cannot be moved in. If it cannot be put back either, it
    #    stays where it was set aside, and the next run restores it (step 3).
    aside = previous_of(site)
    had_previous = site.exists()
    if had_previous:
        try:
            site.rename(aside)  # empty, or carries the marker: checked in step 2
        except OSError as error:
            fail(f"could not set {site} aside as {aside} ({error}); nothing was replaced, and "
                 f"the new folder is in {staging}")
    try:
        staging.rename(site)
    except OSError as error:
        if not had_previous:
            fail(f"could not move {staging} to {site} ({error}); there was no previous folder")
        try:
            aside.rename(site)
        except OSError as second:
            fail(f"could not move {staging} to {site} ({error}), and could not put the previous "
                 f"folder back ({second}); the previous folder is in {aside}, and the next run "
                 "restores it")
        fail(f"could not move {staging} to {site} ({error}); the previous folder is back in "
             "place")
    if had_previous:
        shutil.rmtree(aside)
    left_out = [w for w, ok in (("the pdf", has_pdf), ("the static graph", has_graph),
                                ("the interactive graph", has_interactive)) if not ok]
    print(f"site written to {site}/: {len(named) - len(missing)} of {len(named)} declarations "
          "linked" + (f"; WITHOUT {' and '.join(left_out)}" if left_out else ""))


if __name__ == "__main__":
    main()
