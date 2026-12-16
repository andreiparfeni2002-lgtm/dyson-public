#!/usr/bin/env python3
"""Tests of `blueprint_sync.py` and `blueprint_site.py` on small made-up inputs.

Run from the repository root:

    python3 scripts/test_blueprint_scripts.py

Each case runs one script in a temporary folder. The tests cover invalid blueprint inputs,
site installation and recovery after an interrupted update. They read only the two scripts
from the repository and write all test files in the temporary folder.
"""
import contextlib
import importlib.util
import io
import json
import os
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True  # leave no __pycache__ in scripts/
HERE = Path(__file__).resolve().parent


def load(name: str):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


SYNC = load("blueprint_sync")
SITE = load("blueprint_site")
FAILED = []


def run(module, *args) -> tuple:
    """Run `main` of a script with these arguments; return its exit code and what it printed."""
    out = io.StringIO()
    old = sys.argv
    sys.argv = [module.__name__, *args]
    code = 0
    try:
        with contextlib.redirect_stdout(out):
            module.main()
    except SystemExit as stop:
        code = stop.code or 0
    finally:
        sys.argv = old
    return code, out.getvalue()


def check(name: str, condition: bool, detail: str = "") -> None:
    print(("ok    " if condition else "FAIL  ") + name + (f": {detail}" if detail and not condition
                                                        else ""))
    if not condition:
        FAILED.append(name)


@contextlib.contextmanager
def workspace():
    """A temporary folder, made the current one."""
    old = os.getcwd()
    with tempfile.TemporaryDirectory() as folder:
        os.chdir(folder)
        try:
            yield Path(folder)
        finally:
            os.chdir(old)


# ---------------------------------------------------------------------------------------------
# blueprint_sync.py

ENTRY = {"name": "T", "kind": "theorem", "module": "Dyson.T", "line": 1, "internal": False,
         "structure": False, "instance": False, "ownSorry": False, "onSorry": False,
         "typeUses": [], "valueUses": []}
STATEMENT = ["\\begin{theorem}[A theorem]", "\\label{thm:t}", "\\lean{T}", "Statement.",
             "\\end{theorem}", "\\begin{proof}", "Proof.", "\\end{proof}"]


CONTENT = "\\input{chapter/a}\n"


def sync_case(lines: list, *args, content: str = CONTENT, entries: tuple = (ENTRY,)) -> tuple:
    with workspace():
        chapter = Path("blueprint/src/chapter")
        chapter.mkdir(parents=True)
        (chapter / "a.tex").write_text("\n".join(lines), encoding="utf-8")
        Path("blueprint/src/content.tex").write_text(content, encoding="utf-8")
        Path("blueprint/index.jsonl").write_text(
            "".join(json.dumps(e) + "\n" for e in entries), encoding="utf-8")
        code, out = run(SYNC, *args)
        return code, out, (chapter / "a.tex").read_text(encoding="utf-8")


def replaced(index: int, line: str) -> list:
    return STATEMENT[:index] + [line] + STATEMENT[index + 1:]


def test_sync() -> None:
    check("active: a comment is dropped", SYNC.active("a % b") == "a ")
    check("active: an escaped percent sign is kept", SYNC.active("50\\% of a % b") == "50\\% of a ")
    check("active: a percent sign after a line break is a comment",
          SYNC.active("a \\\\% b") == "a \\\\")

    code, out, text = sync_case(STATEMENT)
    check("sync: a valid statement is accepted and marked",
          code == 0 and text.count("\\leanok % sync") == 2 and "naming 1 declarations" in out, out)
    marked = text.split("\n")
    code, out, _ = sync_case(marked, "--check")
    check("sync: the marked statement passes the check", code == 0, out)

    code, out, _ = sync_case(STATEMENT[:2] + STATEMENT[3:])
    check("sync: a statement with no \\lean is refused", code == 1 and "names no Lean" in out, out)

    # the generated lines are kept, as they would be after someone comments the link out
    commented = [("% " + l if l == "\\lean{T}" else l) for l in marked]
    code, out, _ = sync_case(commented, "--check")
    check("sync: a commented-out \\lean is refused", code == 1 and "names no Lean" in out, out)

    code, out, _ = sync_case(replaced(1, "% \\label{thm:t}"))
    check("sync: a commented-out \\label is refused", code == 1 and "no \\label" in out, out)

    code, out, _ = sync_case(replaced(2, "\\lean{T} % \\lean{U}"))
    check("sync: a name in a comment after the link is ignored", code == 0, out)

    code, out, _ = sync_case(STATEMENT[:4] + STATEMENT[5:])
    check("sync: a statement that is not closed is refused", code == 1 and "not closed" in out, out)

    code, out, _ = sync_case(replaced(2, "\\lean{T,"))
    check("sync: a \\lean that is not closed is refused", code == 1 and "not closed" in out, out)

    code, out, _ = sync_case(STATEMENT[:3] + ["\\lean{T}"] + STATEMENT[3:])
    check("sync: a second \\lean in one statement is refused",
          code == 1 and "second \\lean" in out, out)

    # Malformed links, misplaced statements and unclosed proofs.
    code, out, _ = sync_case(replaced(2, "\\\\lean{T}"))
    check("sync: a line break followed by the text lean{T} is not a link",
          code == 1 and "names no Lean" in out, out)

    code, out, _ = sync_case(
        STATEMENT + ["Text. \\begin{theorem}\\label{thm:extra}No link.\\end{theorem}"])
    check("sync: a statement that begins in the middle of a line is refused",
          code == 1 and "start of a line" in out, out)

    code, out, _ = sync_case(STATEMENT[:-1])
    check("sync: a proof that is not closed is refused", code == 1 and "not closed" in out, out)

    code, out, _ = sync_case(STATEMENT + ["\\begin{proof}", "x", "\\end{proof}"] + STATEMENT[5:])
    check("sync: a proof with no statement before it is refused",
          code == 1 and "follows no statement" in out, out)

    code, out, _ = sync_case(STATEMENT[:7] + ["\\begin{proof}"] + STATEMENT[7:])
    check("sync: a proof inside a proof is refused", code == 1 and "inside" in out, out)

    code, out, _ = sync_case(["\\lean{T}"] + STATEMENT)
    check("sync: a \\lean outside a statement is refused",
          code == 1 and "outside" in out, out)

    code, out, _ = sync_case(replaced(3, "Statement, with 50\\% and a break \\\\ in it."))
    check("sync: an escaped percent sign and a line break in the text are accepted",
          code == 0, out)

    code, out, _ = sync_case(replaced(2, "\\lean{T,") [:3] + ["  }"] + STATEMENT[3:])
    check("sync: a link that runs over two lines is accepted", code == 0, out)

    # Two statements, each proved from the other's theorem.
    second = [l.replace("thm:t", "thm:u").replace("\\lean{T}", "\\lean{U}") for l in STATEMENT]
    t_uses_u = dict(ENTRY, valueUses=["U"])
    u = dict(ENTRY, name="U")
    code, out, _ = sync_case(STATEMENT + second, entries=(t_uses_u, u))
    check("sync: a statement proved from another is accepted", code == 0, out)
    code, out, _ = sync_case(STATEMENT + second, entries=(t_uses_u, dict(u, valueUses=["T"])))
    check("sync: two statements proved from each other are refused",
          code == 1 and "circle" in out, out)

    # The chapters read by the script and those included in the blueprint must be the same.
    code, out, _ = sync_case(STATEMENT, content="% \\input{chapter/a}\n")
    check("sync: a chapter that the blueprint does not include is refused",
          code == 1 and "not included" in out, out)

    code, out, _ = sync_case(STATEMENT, content=CONTENT + "\\input{chapter/b}\n")
    check("sync: an included chapter with no file is refused",
          code == 1 and "no such file" in out, out)

    code, out, _ = sync_case(replaced(2, "\\lean{U}"))
    check("sync: a name that is not in the library is refused",
          code == 1 and "not a declaration" in out, out)


# ---------------------------------------------------------------------------------------------
# blueprint_site.py

def site_inputs() -> None:
    web = Path("blueprint/web")
    web.mkdir(parents=True)
    (web / "index.html").write_text("<html>new</html>", encoding="utf-8")
    Path("blueprint/lean_decls").write_text("", encoding="utf-8")


def old_site(folder: Path) -> None:
    folder.mkdir()
    (folder / SITE.MARKER).write_text("", encoding="utf-8")
    (folder / "old.txt").write_text("the last good copy", encoding="utf-8")


@contextlib.contextmanager
def failing_install():
    """Make the move of the staging folder to its destination fail."""
    real = Path.rename

    def rename(self, target):
        if self.name.endswith(".staging"):
            raise OSError("simulated failure")
        return real(self, target)

    Path.rename = rename
    try:
        yield
    finally:
        Path.rename = real


def test_site() -> None:
    site, aside = Path("site"), Path("site.previous")

    with workspace():
        site_inputs()
        code, out = run(SITE, "site", "--allow-missing")
        check("site: first installation",
              code == 0 and (site / SITE.MARKER).exists() and (site / "index.html").exists()
              and not aside.exists(), out)

    with workspace():
        site_inputs()
        graph = Path("blueprint/dep_graph_document.html")
        (Path("blueprint/web") / graph.name).write_text(
            '<h1 id="doc_title">Dependencies</h1>', encoding="utf-8")
        code, out = run(SITE, "site", "--allow-missing")
        index = (site / "index.html").read_text(encoding="utf-8")
        check("site: the landing page and interactive graph disclose AI authorship",
              code == 0 and "AI-written" in index and "Andrei Alexandru Parfeni" in index
              and "AI-written blueprint" in (site / graph).read_text(encoding="utf-8"), out)

    with workspace():
        site_inputs()
        old_site(site)
        code, out = run(SITE, "site", "--allow-missing")
        check("site: a folder written by the script is replaced",
              code == 0 and not (site / "old.txt").exists() and (site / "index.html").exists()
              and not aside.exists(), out)

    with workspace():
        site_inputs()
        site.mkdir()
        (site / "mine.txt").write_text("not written by the script", encoding="utf-8")
        code, out = run(SITE, "site", "--allow-missing")
        check("site: a folder not written by the script is kept",
              code == 1 and (site / "mine.txt").exists(), out)

    with workspace():
        site_inputs()
        old_site(site)
        with failing_install():
            code, out = run(SITE, "site", "--allow-missing")
        check("site: a failed replacement puts the previous folder back",
              code == 1 and (site / "old.txt").exists() and not aside.exists()
              and "back in place" in out, out)

    with workspace():
        site_inputs()
        old_site(aside)  # an earlier run stopped after setting the folder aside
        with failing_install():
            code, out = run(SITE, "site", "--allow-missing")
        check("site: a failed replacement after an interrupted one keeps the last good copy",
              code == 1 and (site / "old.txt").exists() and not aside.exists(), out)
        code, out = run(SITE, "site", "--allow-missing")
        check("site: and the next run succeeds",
              code == 0 and (site / "index.html").exists() and not aside.exists(), out)

    with workspace():
        site_inputs()
        old_site(aside)
        code, out = run(SITE, "site", "--allow-missing")
        check("site: an interrupted replacement is repaired and then replaced",
              code == 0 and "restored" in out and (site / "index.html").exists()
              and not (site / "old.txt").exists() and not aside.exists(), out)

    with workspace():
        site_inputs()
        old_site(aside)
        site.mkdir()  # empty and without the marker: not a state the script produces
        code, out = run(SITE, "site", "--allow-missing")
        check("site: an ambiguous state is refused and nothing is removed",
              code == 1 and (aside / "old.txt").exists() and site.exists(), out)

    with workspace():
        site_inputs()
        old_site(site)
        old_site(aside)  # the earlier run moved the new folder in and stopped before cleaning up
        code, out = run(SITE, "site", "--allow-missing")
        check("site: a leftover older copy is removed",
              code == 0 and (site / "index.html").exists() and not aside.exists(), out)


if __name__ == "__main__":
    test_sync()
    test_site()
    if FAILED:
        print(f"{len(FAILED)} failed: " + "; ".join(FAILED))
        sys.exit(1)
    print("all passed")
