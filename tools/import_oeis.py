#!/usr/bin/env python3
"""import_oeis.py --source DIR [--check]

Makes this goal's statements from the OEIS folder of Formal Conjectures, and shows that it made
them the way it says.

DIR is a checkout of https://github.com/google-deepmind/formal-conjectures at the commit named in
PIN below. For every number in selection.txt, and for every OEIS file such a file imports, it
writes Oeis/A<number>.lean: the file FormalConjectures/OEIS/<number>.lean with these changes and
no other.

  1. The import of their shared library, FormalConjecturesUtil, becomes an import of Mathlib.
  2. An import of another OEIS file becomes an import of this goal's copy of it.
  3. The attribute entries their library defines (category, AMS, formal_proof, question) are
     dropped. Any other attribute in the same list is kept.
  4. The line that switches off one of their library's linters is dropped.
  5. Every comment and docstring after the licence header is dropped. Their comments quote the
     OEIS, whose text is under CC BY-SA 4.0. That licence's share-alike term does not fit a
     repository under Apache-2.0, so the text is not copied. Their Lean code is under Apache-2.0.
  6. A notice of these changes is put after the licence header, as the licence asks.

For every theorem tagged `research open` in a selected file it writes a named statement in
Oeis/Statements.lean and a manifest in proving-ground/problems/. The description of each
statement comes from words.toml, written by this goal's maintainer and not taken from the source.

A theorem named in withdrawn.toml is left out, and listed in Oeis/EXCLUDED.md with what that file
says: it was settled somewhere else, so it is no longer an open problem. A selected file with no
problem left is not copied.

A theorem is also left out, and listed in Oeis/EXCLUDED.md, when it names a value that their file
leaves as `sorry`. Such a statement asks the solver to supply the value, and no answer to it can
be judged here: every proof would rest on that `sorry`. Oeis/Admissible.lean makes the build fail
if any statement that was kept rests on an axiom the goal does not permit, however it got there.

With --check it writes nothing. It does the same work in memory and fails if any file on disk
differs, if a file is there that it would not write, or if a line that begins a theorem or a
definition in one of their files is missing from the copy. That check is what stands behind the
claim that no statement's text was touched.

Reads DIR, selection.txt, words.toml, withdrawn.toml and proving-ground/goal.toml. Writes only PROBLEMS.md and
under Oeis/ and proving-ground/problems/. Runs nothing from DIR. Needs Python 3.11."""
import argparse, json, os, re, subprocess, sys, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = "f606af160664c5a10952e9a957b100a1cd45bbeb"
PIN_DATE = "2026-11-27"
THEIR_URL = "https://github.com/google-deepmind/formal-conjectures"

UTIL_IMPORT = re.compile(r"^(public |public meta |meta )?import FormalConjecturesUtil[ \t]*$", re.M)
OEIS_IMPORT = re.compile(r"^(public |public meta |meta )?import FormalConjectures\.OEIS\.«?(\d+)»?[ \t]*$", re.M)
OTHER_IMPORT = re.compile(r"^(?:public |public meta |meta )?import (?!Mathlib\b)(\S+)", re.M)
ATTRIBUTES = re.compile(r"@\[([^\]]*)\](\s*)")
THEIR_ATTRIBUTES = ("category", "AMS", "formal_proof", "question")
THEIR_OPTION = re.compile(r"^set_option linter\.style\.formal_proof_palomar \w+ in[ \t]*\n", re.M)
NEEDS_THEIRS = ("answer(", "FormalConjecturesForMathlib", "FormalConjecturesUtil")
HEADER_END = "-/\n"
STARTS = ("theorem ", "lemma ", "def ", "abbrev ", "instance ", "structure ", "inductive ", "class ", "noncomputable def ")
# A line that begins a new top-level thing: where one declaration's text ends.
TOP = re.compile(r"^(?:@\[|theorem |lemma |def |abbrev |opaque |instance |structure |inductive |class |noncomputable |private |protected "
                 r"|open |end |namespace |section|set_option |variable |example |attribute |universe |#)", re.M)
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
OPEN = re.compile(r"@\[([^\]]*\bcategory research open\b[^\]]*)\]\s*(?:theorem|lemma)\s+(\S+)")
BY_SORRY = re.compile(r"^(?:noncomputable\s+)?(?:def|abbrev|opaque)\s+(\S+)")


def without_comments(text):
    """Lean text with every comment and docstring removed. Strings are left alone."""
    out, i, n = [], 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if text[i] == '"' and not (text[i - 1:i] == "'" and text[i + 1:i + 2] == "'"):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1
        elif two == "--":
            while i < n and text[i] != "\n": i += 1
        elif two == "/-":
            depth, i = 1, i + 2
            while i < n and depth:
                if text[i:i + 2] == "/-": depth += 1; i += 2
                elif text[i:i + 2] == "-/": depth -= 1; i += 2
                else: i += 1
            if depth: sys.exit("a comment is never closed")
        else:
            out.append(text[i]); i += 1
    lines = [line.rstrip() for line in "".join(out).split("\n")]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines))


def entries(inside):
    """The entries of an attribute list, split at commas that are not inside a string."""
    out, cur, quote = [], "", False
    for ch in inside:
        if ch == '"': quote = not quote
        if ch == "," and not quote:
            out.append(cur); cur = ""
        else:
            cur += ch
    return [e.strip() for e in out + [cur] if e.strip()]


def without_their_attributes(text):
    def one(m):
        all_ = entries(m.group(1)); kept = [e for e in all_ if e.split()[0] not in THEIR_ATTRIBUTES]
        if len(kept) == len(all_): return m.group(0)
        return "@[%s]%s" % (", ".join(kept), m.group(2)) if kept else ""
    return ATTRIBUTES.sub(one, text)


def notice(number):
    return ("\n/-\nThis file is a copy of FormalConjectures/OEIS/%s.lean from\n%s\nat commit %s, changed by\n"
            "tools/import_oeis.py of this repository, and in no other way: its import of FormalConjecturesUtil is\n"
            "an import of Mathlib, an import of another OEIS file is an import of this goal's copy of it, the\n"
            "attribute entries category, AMS, formal_proof and question are dropped, the line that sets the\n"
            "option linter.style.formal_proof_palomar is dropped, and every comment and docstring after the\n"
            "licence header is dropped. No statement is changed.\n-/\n") % (number, THEIR_URL, PIN)


def copy_of(number, source, copies, why_not):
    """The copy of one of their files, and of every OEIS file it imports. Fills `copies`."""
    if number in copies or number in why_not: return
    path = os.path.join(source, "FormalConjectures", "OEIS", number + ".lean")
    if not os.path.exists(path):
        why_not[number] = "is not in their repository"; return
    text = open(path, encoding="utf-8").read()
    if HEADER_END not in text or not text.startswith("/-") or "Apache License" not in text.split(HEADER_END, 1)[0]:
        why_not[number] = "has no licence header"; return
    head, rest = text.split(HEADER_END, 1)
    code = without_comments(rest)            # their code, attributes still in place
    body = THEIR_OPTION.sub("", without_their_attributes(UTIL_IMPORT.sub(lambda m: (m.group(1) or "") + "import Mathlib", code)))
    for word in NEEDS_THEIRS:
        if word in OEIS_IMPORT.sub("", body):
            why_not[number] = "uses " + word.rstrip("("); return
    other = OTHER_IMPORT.findall(OEIS_IMPORT.sub("", body))
    if other:
        why_not[number] = "imports " + other[0]; return
    copies[number] = None
    for _, dep in OEIS_IMPORT.findall(body):
        copy_of(dep, source, copies, why_not)
        if dep in why_not:
            del copies[number]; why_not[number] = "imports OEIS %s, which %s" % (dep, why_not[dep]); return
    body = OEIS_IMPORT.sub(lambda m: (m.group(1) or "") + "import Oeis.A" + m.group(2), body)
    body = re.sub(r"\n{3,}", "\n\n", body)
    copies[number] = (head + HEADER_END + notice(number) + "\n" + body.strip("\n") + "\n", text, code)


def declarations(code):
    """The text of each top-level declaration, from its first line to the next one's."""
    at = [m.start() for m in TOP.finditer(code)] + [len(code)]
    return [code[a:b] for a, b in zip(at, at[1:])]


def left_as_sorry(code):
    """The names of the values their file defines by `sorry`."""
    names = []
    for d in declarations(code):
        m = BY_SORRY.match(d)
        if m and re.search(r":=\s*(?:by\s+)?sorry\s*$", d.strip()): names.append(m.group(1))
    return names


def open_theorems(code):
    """Each theorem tagged open: its full name, its short name, and the text of its declaration."""
    found = []
    for m in OPEN.finditer(code):
        stack = []
        for line in code[:m.start()].split("\n"):
            w = line.split()
            if len(w) >= 2 and w[0] == "namespace": stack.append(("namespace", w[1]))
            elif len(w) >= 1 and (w[0] == "section" or w[:2] == ["noncomputable", "section"]): stack.append(("section", ""))
            elif len(w) >= 1 and w[0] == "end" and stack: stack.pop()
        name = m.group(2).rstrip(":")
        nxt = TOP.search(code, m.end())
        found.append((".".join([n for kind, n in stack if kind == "namespace"] + [name]), name, code[m.end():nxt.start() if nxt else len(code)]))
    return found


def q(s):
    return json.dumps(s, ensure_ascii=False)


def plan(source):
    numbers = [l.strip() for l in open(os.path.join(ROOT, "selection.txt"), encoding="utf-8") if l.strip() and not l.startswith("#")]
    words = tomllib.load(open(os.path.join(ROOT, "words.toml"), "rb"))
    wpath = os.path.join(ROOT, "withdrawn.toml")
    withdrawn = tomllib.load(open(wpath, "rb")) if os.path.exists(wpath) else {}
    settled, met = [], set()
    goal = tomllib.load(open(os.path.join(ROOT, "proving-ground", "goal.toml"), "rb"))
    permitted = goal["permitted_axioms"]
    copies, why_not = {}, {}
    for n in numbers: copy_of(n, source, copies, why_not)
    if why_not: sys.exit("cannot copy: %s" % why_not)
    files, problems, excluded, seen = {}, [], [], set()
    for n in sorted(copies, key=int):
        copy, original, code = copies[n]
        for line in original.split("\n"):
            if line.startswith(STARTS) and re.split(r"\s--", line)[0].rstrip() not in copy:
                sys.exit("OEIS %s: a line that begins a theorem or a definition is not in the copy: %r" % (n, line[:80]))
        files["Oeis/A%s.lean" % n] = copy
        if n not in numbers: continue
        sorries = left_as_sorry(code)
        kept = 0
        for full, short, text in open_theorems(code):
            if not LEAN_NAME.fullmatch(full): sys.exit("OEIS %s: %r is not a name this tool handles" % (n, full))
            named = [s for s in sorries if re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(s), text)]
            if named:
                excluded.append((n, full, named[0])); continue
            if full in withdrawn:
                w = withdrawn[full]; met.add(full)
                if sorted(w) != ["how", "when", "where"]: sys.exit("withdrawn.toml: %s needs exactly how, when and where" % full)
                settled.append((n, full, w)); continue
            kept += 1
            pid = ("a%s_%s" % (n, re.sub(r"[^a-z0-9]+", "_", short.lower()).strip("_")))[:63]
            if pid in seen: sys.exit("two problems would be called %s" % pid)
            if pid not in words: sys.exit("words.toml has no description of %s (%s)" % (pid, full))
            seen.add(pid); problems.append((pid, n, full, words[pid]))
        if not kept:
            # nothing of this file is a problem here; it is copied only if a copied file imports it
            if not any(re.search(r"^(?:public |public meta |meta )?import Oeis\.A%s[ \t]*$" % n, c[0], re.M) for m, c in copies.items() if m != n):
                del files["Oeis/A%s.lean" % n]
    unmet = sorted(set(withdrawn) - met)
    if unmet: sys.exit("withdrawn.toml names theorems that are not open theorems of a selected file: %s" % unmet)
    stale = sorted(set(words) - seen)
    if stale: sys.exit("words.toml describes problems that do not exist: %s" % stale)
    if sorted(goal["roots"]) != sorted(seen):
        sys.exit("proving-ground/goal.toml must name every problem as a root, and no other: missing %s, extra %s"
                 % (sorted(seen - set(goal["roots"])), sorted(set(goal["roots"]) - seen)))

    stm = ["import Oeis.A%s" % n for n in sorted(copies, key=int) if "Oeis/A%s.lean" % n in files]
    stm += ["", "/-!", "# One named statement per problem", "",
            "Each is the type of a theorem that Formal Conjectures states and tags as open, taken by name.",
            "Nothing in this goal handles the text of a statement. Written by tools/import_oeis.py.", "-/", ""]
    table = ["# The problems", "", "Written by `tools/import_oeis.py`. The descriptions are this goal's own, from `words.toml`: each",
             "says what the Lean statement says, and the Lean statement is what is judged.", "",
             "Notation: p(n) is the n-th prime, with p(1) = 2; pi(x) is the number of primes up to x; phi is Euler's",
             "totient; tau(n) is the number of divisors of n and sigma(n) is their sum; C(n, k) is a binomial coefficient.", "",
             "| Problem | OEIS | Their theorem | In our words |", "| --- | --- | --- | --- |"]
    for pid, n, full, said in problems:
        stm += ["/-- OEIS A%06d: `%s` in Formal Conjectures, tagged open there on %s. -/" % (int(n), full, PIN_DATE),
                "abbrev OeisGoal.%s.Statement : Prop := type_of%% @%s" % (pid, full), ""]
        table.append("| `%s` | [A%06d](https://oeis.org/A%06d) | `%s` | %s |" % (pid, int(n), int(n), full, said.replace("|", "\\|")))
        files["proving-ground/problems/%s.toml" % pid] = "\n".join([
            "id = " + q(pid), 'kind = "settle"', "theorem = " + q("OeisGoal." + pid), "statement = " + q("OeisGoal.%s.Statement" % pid),
            'level = "open"', "places = 3", "uses = []", 'fidelity = "unreviewed"',
            "note = " + q("Prove it or refute it: its truth is not known to this goal. The statement is `%s` of Formal Conjectures, read here against "
                          "Mathlib v4.36.0 and not against the Mathlib it was written for. Its file is Oeis/A%s.lean. It was tagged open on %s; "
                          "look for a later result before you spend time." % (full, n, PIN_DATE)),
            "", "[source]", "id = " + q("OEIS A%06d" % int(n)), "address = " + q("https://oeis.org/A%06d" % int(n)),
            "formal_conjectures = " + q("%s/blob/%s/FormalConjectures/OEIS/%s.lean" % (THEIR_URL, PIN, n)),
            "open_checked = " + q(PIN_DATE), "in_words = " + q(said),
            "in_words_by = " + q("this goal's maintainer, from the Lean statement; not the source's text"), ""])
    files["Oeis/Statements.lean"] = "\n".join(stm)
    files["PROBLEMS.md"] = "\n".join(table) + "\n"

    files["Oeis/Admissible.lean"] = "\n".join([
        "import Oeis.Statements", "import Lean", "",
        "/-!", "# No statement rests on an axiom the goal does not permit", "",
        "A statement that rests on `sorryAx`, or on any axiom outside the goal's list, cannot be answered:",
        "every proof of it, and every refutation, would rest on that axiom and be refused. This file makes",
        "the build fail if one is offered. Written by tools/import_oeis.py from proving-ground/goal.toml.", "-/", "",
        "open Lean Elab Command in",
        "/-- Fails if a named statement rests on an axiom outside the permitted ones. -/",
        'elab "#statements_rest_only_on_permitted_axioms " ids:ident* : command => do',
        "  let permitted := [%s]" % ", ".join("``" + a for a in permitted),
        "  let mut bad : Array String := #[]",
        "  for id in ids do",
        "    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id",
        "    for a in (← Lean.collectAxioms n) do",
        '      unless permitted.contains a do bad := bad.push s!"{n} rests on {a}"',
        '  unless bad.isEmpty do throwError "{bad.size} statements cannot be answered:\\n{"\\n".intercalate bad.toList}"',
        '  logInfo m!"{ids.size} statements rest only on the permitted axioms"', "",
        "#statements_rest_only_on_permitted_axioms"] + ["  OeisGoal.%s.Statement" % pid for pid, _, _, _ in problems] + [""])

    out = ["# Left out", "", "Written by `tools/import_oeis.py`. These theorems are tagged open in the selected files and are not",
           "problems of this goal, because no answer to them could be judged.", ""]
    for n, full, name in excluded:
        out.append("- `%s` (OEIS A%06d): its statement names `%s`, a value that their file defines as `sorry` for the solver to "
                   "supply. A proof would rest on that `sorry`." % (full, int(n), name))
    if not excluded: out.append("None.")
    out += ["", "## Settled somewhere else", "", "These were tagged open at the pinned commit and are not problems of this goal, because a proof or a",
            "refutation of the same Lean statement was published elsewhere. From `withdrawn.toml`.", ""]
    for n, full, w in settled:
        out.append("- `%s` (OEIS A%06d): %s on %s. See %s" % (full, int(n), w["how"], w["when"], w["where"]))
    if not settled: out.append("None.")
    files["Oeis/EXCLUDED.md"] = "\n".join(out) + "\n"
    return files, problems, excluded + settled


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    ap.add_argument("--source", required=True); ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    if os.path.isdir(os.path.join(a.source, ".git")):
        head = subprocess.run(["git", "-C", a.source, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    else:
        head = open(os.path.join(a.source, "COMMIT"), encoding="utf-8").read().strip() if os.path.exists(os.path.join(a.source, "COMMIT")) else ""
    if head != PIN: sys.exit("DIR is at %r, and this goal is pinned to %s" % (head, PIN))
    files, problems, excluded = plan(a.source)
    mine = lambda rel: rel == "PROBLEMS.md" or rel.startswith("Oeis/") or rel.startswith("proving-ground/problems/")
    on_disk = [os.path.join(d, f) for d in ("Oeis", os.path.join("proving-ground", "problems"))
               for f in (sorted(os.listdir(os.path.join(ROOT, d))) if os.path.isdir(os.path.join(ROOT, d)) else [])]
    stray = [p for p in on_disk if p.replace(os.sep, "/") not in files]
    count = "%d copies, %d statements, %d left out" % (sum(r.startswith("Oeis/A") and r.endswith(".lean") and r != "Oeis/Admissible.lean" for r in files), len(problems), len(excluded))
    if a.check:
        bad = [rel for rel, text in sorted(files.items()) if not os.path.exists(os.path.join(ROOT, rel)) or open(os.path.join(ROOT, rel), encoding="utf-8").read() != text]
        if bad or stray: sys.exit("differs from what the import would write: %s; not written by the import: %s" % (bad, stray))
        print("%d files are exactly what the import writes from commit %s: %s" % (len(files), PIN[:7], count))
        return
    for rel, text in files.items():
        assert mine(rel)
        path = os.path.join(ROOT, rel); os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w", encoding="utf-8").write(text)
    for p in stray: os.unlink(os.path.join(ROOT, p))
    print("wrote %d files: %s; removed %d" % (len(files), count, len(stray)))


if __name__ == "__main__":
    main()
