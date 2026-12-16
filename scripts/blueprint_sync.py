#!/usr/bin/env python3
"""Keep the blueprint in step with the Lean library.

Run from the repository root, after `lake build`:

    lake env lean scripts/BlueprintIndex.lean > blueprint/index.jsonl
    python3 scripts/blueprint_sync.py            # rewrite the generated lines
    python3 scripts/blueprint_sync.py --check    # fail if they are out of date

A statement of the blueprint names its Lean declarations with `\\lean{...}`. For each such
statement this script writes three things, on lines that end with `% sync`, and nothing else:

* `\\leanok` in the statement, because the declarations exist (the script fails if one does not);
* `\\leanok` in the proof that follows, if and only if every declaration is a theorem whose own
  proof contains no `sorry`; otherwise `\\notproved` in the statement, which prints a notice;
* `\\restsonunproved` in a statement whose Lean proof is complete and uses a declaration whose
  proof is a `sorry`, which prints a notice too;
* `\\uses{...}` in the statement and in the proof: the other statements of the blueprint that
  the Lean types, respectively the Lean proofs, depend on. A dependency that passes through
  declarations the blueprint does not name is followed until it reaches one that it does.

The colours and arrows of the dependency graph come from the Lean terms. The blueprint is
AI-written. Andrei Alexandru Parfeni has reviewed and verified its contents. This script does
not check the prose.

It also fails if a definition or an unproved statement of the library is missing from the
blueprint, unless it is listed in `blueprint/not_in_blueprint.txt`, and if a statement of the
blueprint names no Lean declaration, unless its label is listed in
`blueprint/informal_statements.txt`. Neither file exists at present: there are no exceptions.
"""
import json
import re
import sys
from pathlib import Path

SRC = Path("blueprint/src/chapter")
CONTENT = Path("blueprint/src/content.tex")
INDEX = Path("blueprint/index.jsonl")
EXEMPT = Path("blueprint/not_in_blueprint.txt")
INFORMAL = Path("blueprint/informal_statements.txt")
NODE_ENVS = ("theorem", "proposition", "lemma", "corollary", "definition")
MARK = "% sync"


def fail(message: str) -> None:
    print(f"blueprint_sync: {message}")
    sys.exit(1)


def load_index() -> dict:
    if not INDEX.exists():
        fail(f"{INDEX} is missing; run `lake env lean scripts/BlueprintIndex.lean > {INDEX}`")
    index = {}
    for line in INDEX.read_text(encoding="utf-8").splitlines():
        if line.startswith("{"):
            entry = json.loads(line)
            index[entry["name"]] = entry
    return index


class Node:
    def __init__(self, path, env, begin):
        self.path, self.env, self.begin = path, env, begin
        self.end = None
        self.label = None
        self.names = []
        self.lean_line = None
        self.proof_begin = None


def active(line: str) -> str:
    """The part of a line that TeX reads: up to the first percent sign that is not escaped."""
    out, i = [], 0
    while i < len(line):
        if line[i] == "\\" and i + 1 < len(line):
            out.append(line[i:i + 2])
            i += 2
        elif line[i] == "%":
            break
        else:
            out.append(line[i])
            i += 1
    return "".join(out)


def controls(line: str) -> list:
    """The control words of the active part of a line, as pairs (position, name).

    A backslash followed by letters is a control word. A backslash followed by anything else is
    a control symbol of two characters, such as `\\\\` or `\\%`, and what follows it is ordinary
    text: in `\\\\lean{T}` TeX reads a line break and then the letters `lean`.
    """
    found, i = [], 0
    while i < len(line):
        if line[i] != "\\":
            i += 1
        elif i + 1 < len(line) and line[i + 1].isalpha():
            j = i + 1
            while j < len(line) and line[j].isalpha():
                j += 1
            found.append((i, line[i + 1:j]))
            i = j
        else:
            i += 2
    return found


def parse(path: Path, lines: list) -> list:
    """Find the statements of one chapter and the proof that follows each.

    Only the active part of each line is read: a `\\lean{...}`, a `\\label{...}` or a
    `\\begin{...}` in a TeX comment is not there for TeX and is not there for this script.
    Commands are recognized as TeX recognizes them (`controls`), not as substrings.

    The layout is restricted, and anything else is an error: the `\\begin` and `\\end` of a
    statement or of a proof start their line; statements and proofs are not nested; every
    statement and every proof is closed; a proof directly follows a statement; a `\\lean` is
    inside a statement, once. Line numbers are those of `lines`.
    """
    nodes, current, last, proof = [], None, None, None
    text = [active(line) for line in lines]
    for i, line in enumerate(text):
        stripped = line.strip()
        indent = len(line) - len(line.lstrip())
        words = controls(line)
        # the environments that open or close on this line
        for pos, name in words:
            if name not in ("begin", "end"):
                continue
            m = re.match(r"\{(\w+)\}", line[pos + len(name) + 1:])
            env = m.group(1) if m else None
            if env not in NODE_ENVS and env != "proof":
                continue
            if pos != indent:
                fail(f"{path}:{i + 1}: \\{name}{{{env}}} is not at the start of a line")
            if name == "begin" and env == "proof":
                if proof is not None or current is not None:
                    fail(f"{path}:{i + 1}: a proof begins inside a statement or a proof that "
                         "is not closed")
                if last is None:
                    fail(f"{path}:{i + 1}: this proof follows no statement")
                last.proof_begin = proof = i
                last = None
            elif name == "end" and env == "proof":
                if proof is None:
                    fail(f"{path}:{i + 1}: \\end{{proof}} closes no proof")
                proof = None
            elif name == "begin":
                if current is not None or proof is not None:
                    fail(f"{path}:{i + 1}: a {env} begins inside a statement or a proof that "
                         "is not closed")
                current = Node(path, env, i)
                last = None
            else:
                if current is None or current.env != env:
                    fail(f"{path}:{i + 1}: \\end{{{env}}} closes no {env}")
                current.end = i
                if current.label is None:
                    fail(f"{path}:{current.begin + 1}: a statement has no \\label")
                nodes.append(current)
                last, current = current, None
        for pos, name in words:
            if name == "label" and current is not None and current.end is None:
                if m := re.match(r"\{([^}]*)\}", line[pos + 6:]):
                    current.label = current.label or m.group(1)
            if name != "lean" or not line[pos + 5:].startswith("{"):
                continue
            if current is None:
                fail(f"{path}:{i + 1}: a \\lean outside a statement")
            if current.lean_line is not None:
                fail(f"{path}:{i + 1}: a second \\lean in the statement that begins on line "
                     f"{current.begin + 1}; put all the names in one \\lean{{...}}")
            # the list of names may run over several lines
            j, joined = i, line[pos + 6:]
            while "}" not in joined:
                j += 1
                if j >= len(text) or any(n in ("begin", "end") for _, n in controls(text[j])):
                    fail(f"{path}:{i + 1}: \\lean{{ is not closed")
                joined += " " + text[j]
            current.names += [n.strip() for n in joined.split("}", 1)[0].split(",") if n.strip()]
            current.lean_line = j
        if current is None and proof is None and stripped and last is not None \
                and (not nodes or nodes[-1].end != i):
            # anything but a blank line or a comment separates a statement from a later proof
            last = None
    if current is not None:
        fail(f"{path}:{current.begin + 1}: this {current.env} is not closed")
    if proof is not None:
        fail(f"{path}:{proof + 1}: this proof is not closed")
    return nodes


def chapters() -> list:
    """The chapter files, after checking that they are the chapters of the blueprint.

    The statements are read from the files of `SRC`; the pdf and the web pages are built from
    the chapters that `CONTENT` includes. If the two differ, a chapter left out of the blueprint
    would still satisfy the coverage check, or a chapter of the blueprint would not be checked.
    """
    files = sorted(SRC.glob("*.tex"))
    if not CONTENT.exists():
        fail(f"{CONTENT} is missing")
    included = set()
    for line in CONTENT.read_text(encoding="utf-8").split("\n"):
        line = active(line)
        for pos, name in controls(line):
            if name == "input" and (m := re.match(r"\{chapter/([^}]*)\}", line[pos + 6:])):
                included.add(m.group(1).removesuffix(".tex"))
    present = {f.stem for f in files}
    for name in sorted(present - included):
        fail(f"{SRC}/{name}.tex is not included by {CONTENT}")
    for name in sorted(included - present):
        fail(f"{CONTENT} includes chapter/{name}, and there is no such file in {SRC}")
    return files


def main() -> None:
    check = "--check" in sys.argv
    index = load_index()
    exempt = set()
    if EXEMPT.exists():
        exempt = {l.split()[0] for l in EXEMPT.read_text(encoding="utf-8").splitlines()
                  if l.strip() and not l.startswith("#")}

    informal = set()
    if INFORMAL.exists():
        informal = {l.split()[0] for l in INFORMAL.read_text(encoding="utf-8").splitlines()
                    if l.strip() and not l.startswith("#")}

    files = chapters()
    texts = {}
    for path in files:
        kept = [l for l in path.read_text(encoding="utf-8").split("\n") if not l.rstrip().endswith(MARK)]
        texts[path] = kept
    nodes = [n for path in files for n in parse(path, texts[path])]

    owner = {}
    for node in nodes:
        for name in node.names:
            if name not in index:
                fail(f"{node.path}: \\lean{{{name}}} is not a declaration of the library")
            if name in owner:
                fail(f"{name} is named by two statements, {owner[name].label} and {node.label}")
            owner[name] = node
    labels = {}
    for node in nodes:
        if node.label in labels:
            fail(f"the label {node.label} is used twice")
        labels[node.label] = node

    def constructors(name):
        return [e for e in index.values()
                if e["kind"] == "constructor" and e["name"].rsplit(".", 1)[0] == name]

    def reach(start, me):
        """Statements reached from the constants `start`, through declarations with no statement."""
        seen, found, stack = set(), [], list(start)
        while stack:
            name = stack.pop()
            if name in seen or name not in index:
                continue
            seen.add(name)
            if name in owner:
                if owner[name] is not me and owner[name].label not in found:
                    found.append(owner[name].label)
                continue
            entry = index[name]
            stack += entry["typeUses"] + entry["valueUses"]
        return found

    order = {node.label: k for k, node in enumerate(nodes)}
    inserts = {path: {} for path in files}
    arrows = {}
    for node in nodes:
        if not node.names:
            # A statement with no Lean name gets no mark and no arrow, and would pass every
            # check below. It has to be declared as informal, by its label, in INFORMAL.
            if node.label not in informal:
                fail(f"{node.path}: {node.label} names no Lean declaration; add \\lean{{...}}, "
                     f"or list the label in {INFORMAL}")
            continue
        entries = [index[n] for n in node.names]
        is_definition = node.env == "definition"
        statement_start = []
        proof_start = []
        for e in entries:
            statement_start += e["typeUses"]
            if e["kind"] != "theorem":
                statement_start += e["valueUses"]
                for c in constructors(e["name"]):
                    statement_start += c["typeUses"]
            else:
                proof_start += e["valueUses"]
        s_uses = sorted(reach(statement_start, node), key=order.get)
        p_uses = sorted((u for u in reach(proof_start, node) if u not in s_uses), key=order.get)
        arrows[node.label] = s_uses + p_uses
        if is_definition and any(e["kind"] == "theorem" for e in entries):
            fail(f"{node.label} is a definition but names the theorem {node.names}")
        proved = all(e["kind"] == "theorem" and not e["ownSorry"] for e in entries)
        is_theorem = all(e["kind"] == "theorem" for e in entries)
        if not is_definition and not is_theorem:
            fail(f"{node.label} is not a definition but names a definition")
        if is_theorem and proved and node.proof_begin is None:
            fail(f"{node.path}: {node.label} is proved in Lean and has no proof environment")
        if is_theorem and not proved and node.proof_begin is not None:
            fail(f"{node.path}: {node.label} has a proof environment and its Lean proof is a sorry")
        after_lean = ["\\leanok " + MARK]
        if is_theorem and not proved:
            after_lean.append("\\notproved " + MARK)
        elif is_theorem and any(e["onSorry"] for e in entries):
            after_lean.append("\\restsonunproved " + MARK)
        if s_uses:
            after_lean.append("\\uses{" + ", ".join(s_uses) + "} " + MARK)
        inserts[node.path][node.lean_line] = after_lean
        if node.proof_begin is not None:
            after_proof = ["\\leanok " + MARK]
            if p_uses:
                after_proof.append("\\uses{" + ", ".join(p_uses) + "} " + MARK)
            inserts[node.path][node.proof_begin] = after_proof

    # The arrows must not go round in a circle: two statements that each use a declaration of
    # the other cannot be read in any order, and the declarations have to be grouped otherwise.
    state = {}

    def visit(label, trail):
        if state.get(label) == "done":
            return
        if state.get(label) == "open":
            cycle = trail[trail.index(label):] + [label]
            fail("the statements depend on each other in a circle: " + " -> ".join(cycle))
        state[label] = "open"
        for used in arrows.get(label, []):
            visit(used, trail + [label])
        state[label] = "done"

    for node in nodes:
        visit(node.label, [])

    stale = []
    for path in files:
        out = []
        for i, line in enumerate(texts[path]):
            out.append(line)
            out += inserts[path].get(i, [])
        new = "\n".join(out)
        if new != path.read_text(encoding="utf-8"):
            stale.append(path)
            if not check:
                path.write_text(new, encoding="utf-8")

    # coverage: every definition and every unproved statement has a place in the blueprint
    missing = []
    for e in index.values():
        if e["internal"] or e["line"] == 0 or e["name"] in owner or e["name"] in exempt:
            continue
        if e["instance"] or e["name"].rsplit(".", 1)[-1] in ("recOn", "casesOn"):
            continue
        if e["kind"] in ("def", "inductive") or e["ownSorry"]:
            missing.append(e)
    n_def = sum(1 for n in nodes if n.env == "definition")
    n_thm = sum(1 for n in nodes if n.env != "definition" and n.names)
    n_open = sum(1 for n in nodes if n.names and n.env != "definition"
                 and any(index[x]["ownSorry"] for x in n.names))
    print(f"blueprint: {len(nodes)} statements ({n_def} definitions, {n_thm} results of which "
          f"{n_open} have no Lean proof), naming {len(owner)} declarations")
    if missing:
        for e in sorted(missing, key=lambda e: (e["module"], e["line"])):
            what = "unproved statement" if e["ownSorry"] else "definition"
            print(f"  not in the blueprint: {what} {e['name']} ({e['module']}:{e['line']})")
        if "--allow-missing" not in sys.argv:
            fail(f"{len(missing)} definitions or unproved statements are not in the blueprint")
    if check and stale:
        fail("generated lines are out of date in " + ", ".join(str(p) for p in stale)
             + "; run scripts/blueprint_sync.py")
    print("blueprint: generated lines are up to date" if not stale
          else f"blueprint: rewrote {len(stale)} files")


if __name__ == "__main__":
    main()
