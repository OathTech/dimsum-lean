"""Compare compiled DimSum declarations and proof references at be5a4cc."""

import argparse
from collections import Counter
from hashlib import md5
import json
import os
from pathlib import Path
import re
import sys
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
from typing import NamedTuple, Optional

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LIBS = {"dimsum": "dimsum.core", "dimsum_examples": "dimsum.examples"}
KINDS = {"ax", "prf", "inst", "def", "ind", "rec", "constr", "proj", "abbrev"}
PREFIX = "Rocq.dimsum."


class Declaration(NamedTuple):
    kind: str
    proof: bool
    predicate: bool
    families: list
    signature: set
    body: set
    expanded: Optional[list] = None


def unique(table, name, value):
    if name in table:
        raise ValueError(f"duplicate entry for {name}")
    table[name] = value


def inventory(source):
    modules, ports = {}, {}
    for line in (source / "_CoqProject").read_text().splitlines():
        if line.startswith("#") or not line.endswith(".v"):
            continue
        root, subpath = line[:-2].split("/", 1)
        unique(modules, line, LIBS[root] + "." + subpath.replace("/", "."))
    for path in (ROOT / "DimSum").rglob("*.lean"):
        header = path.read_text().splitlines()[:4]
        for line in header:
            m = re.search(r"\b(dimsum(?:_examples)?/[\w/]+\.v) at be5a4cc\b", line)
            if m:
                unique(ports, m[1], path)
    if not modules or modules.keys() != ports.keys():
        raise ValueError(f"check the list of active files {sorted(modules.keys() ^ ports.keys())}")
    return {mod: (source / file, ports[file]) for file, mod in modules.items()}


def scan(files):
    imports, exports = set(), set()
    kinds, aliases, port_names = {}, {}, {}
    ordered = 0
    for module, (src, port) in files.items():
        lean = ".".join(port.relative_to(ROOT).with_suffix("").parts)
        unique(port_names, lean, module)
        data = src.read_bytes()
        records = src.with_suffix(".glob").read_text().splitlines()
        digest = md5(data, usedforsecurity=False).hexdigest()
        if records[:2] != [f"DIGEST {digest}", f"F{module}"] or not src.with_suffix(".vo").is_file():
            raise ValueError(f"rebuild the Rocq checkout including {src}")

        positions = {}
        for row in records[2:]:
            fields = row.split()
            if not fields:
                continue
            if row.startswith("R") and fields[-1] == "lib" and fields[1] in files:
                edge = module, fields[1]
                imports.add(edge)
                offset = int(fields[0][1:].split(":")[0])
                # These Require commands can extend over several lines.
                command = data[:offset].rsplit(b".\n", 1)[-1]
                mode = re.search(rb"\bRequire\s+(Import|Export)\b", command)
                if not mode:
                    raise ValueError(f"unknown Require form before byte {offset} in {src}")
                if mode[1] == b"Export":
                    exports.add(edge)
            if fields[0] in KINDS:
                tag, loc, namespace, ident = fields
                n = ".".join(p for p in (module, namespace, ident) if p != "<>")
                positions.setdefault(n, int(loc.split(":")[0]))
                kinds[n] = tag
        text = port.read_text().replace("«", "").replace("»", "")
        names = re.findall(r"\brocq_alias\s+(dimsum\.[^\] ,\s]+)", text)
        for n in names:
            if not n.startswith(module + "."):
                raise ValueError(f"{n} in the wrong module {port}")
            unique(aliases, n, lean)
        source_order = [n for n in sorted(positions, key=positions.get) if n in names]
        port_order = [n for n in names if n in positions]
        if source_order != port_order:
            a, b = next((a, b) for a, b in zip(source_order, port_order) if a != b)
            print(f"Different order in {module}, Rocq {a}, Lean {b}")
        else:
            ordered += len(source_order)
    print(f"{len(files)} files, {len(aliases)} aliases, {ordered} shared names in order")
    return kinds, aliases, port_names, imports, exports


def query(files, work, programs=False):
    plugin = work / "dimsum-review"
    plugin.mkdir()
    copyfile(HERE / "dependencies.ml", plugin / "dependencies.ml")
    (plugin / "META").write_text(
        'package "plugin" (\n'
        ' version = "1"\n'
        ' requires = "rocq-runtime.vernac"\n'
        ' plugin(native) = "dependencies.cmxs"\n'
        ')\n'
    )
    commands = [f"Require {m}." for m in files]
    commands += ['Declare ML Module "dimsum-review.plugin".', "DimSumReferences."]
    (work / "Query.v").write_text("\n".join(commands) + "\n")
    run(["ocamlfind", "ocamlopt", "-thread", "-rectypes", "-package", "rocq-runtime.vernac",
         "-shared", "-o", "dependencies.cmxs", "dependencies.ml"], cwd=plugin, check=True)
    path = os.pathsep.join(filter(None, [str(work), os.getenv("OCAMLPATH")]))
    run(["rocq", "compile", "-q", *loadpath(files), "Query.v"], cwd=work, check=True,
        env=dict(os.environ, OCAMLPATH=path, DIMSUM_ROCQ=str(work / "rocq.tsv"),
                 DIMSUM_PROGRAMS=str(work / "programs.tsv") if programs else ""))
    run(["lake", "--no-cache", "env", "lean", "review/Dependencies.lean"], cwd=ROOT, check=True,
        env=dict(os.environ, DIMSUM_LEAN=str(work / "lean.jsonl")))


def loadpath(files):
    base = files["dimsum.core.base"][0].parents[1]
    return [part for lib, mod in LIBS.items() for part in ("-Q", str(base / lib), mod)]


def load(work):
    rocq, lean, deps, owner = {}, {}, {}, {}
    for line in (work / "rocq.tsv").read_text().splitlines():
        n, kind, proof, pred, families, ty, body = line.split("\t")
        unique(rocq, n, Declaration(kind, json.loads(proof), json.loads(pred),
                                    families.split(",") if families else [], set(ty.split()),
                                    set(body.split())))
    mod = None
    with (work / "lean.jsonl").open() as stream:
        for line in stream:
            entry = json.loads(line)
            if len(entry) == 2:
                mod, edges = entry
                unique(deps, mod, edges)
            else:
                n, kind, proof, pred, families, ty, body, expanded = entry
                unique(lean, n, Declaration(kind, proof, pred, families, set(ty), set(body),
                                             expanded))
                owner[n] = mod
    if not rocq or not lean:
        raise ValueError("empty compiled report")
    return rocq, lean, deps, owner


def check_imports(modules, deps, imports, exports):
    actual, public = set(), set()
    for name, src in modules.items():
        for dep, exported in deps[name]:
            if dep in modules:
                edge = src, modules[dep]
                actual.add(edge)
                if exported:
                    public.add(edge)
    print(f"Imports {len(actual & imports)}/{len(imports)}, public exports "
          f"{len(public & exports)}/{len(exports)}, {len(public - exports)} more public in Lean")
    for label, pairs in [("Missing", imports - actual), ("Extra", actual - imports),
                         ("Missing public", exports - public)]:
        for src, dep in sorted(pairs):
            print(f"{label} import {src} -> {dep}")


def check_sorts(paired, aliases, rocq, lean):
    changed = {n for n in paired if rocq[n].proof != lean[aliases[n]].proof}
    print(f"Proof or data {len(paired - changed)}/{len(paired)}")
    for n in sorted(changed):
        print("Different result sort", n, aliases[n])
    inds = {n for n in paired if rocq[n].kind == "Ind"}
    mismatch = {n for n in inds if rocq[n].predicate != lean[aliases[n]].predicate}
    print(f"Inductive result sort {len(inds - mismatch)}/{len(inds)}")
    for n in sorted(mismatch):
        print("Different inductive sort", n, aliases[n])

    counts = Counter()
    for n in sorted(paired):
        a = rocq[n].families
        b = lean[aliases[n]].families
        if not a and not b:
            counts["empty"] += 1
        elif [x[:-1] for x in a] != [x[:-1] for x in b]:
            counts["different"] += 1
        elif a != b:
            counts["mismatch"] += 1
            print(f"Different family sorts {n} {a} -> {aliases[n]} {b}")
        else:
            counts["match"] += 1
    print(f"Sort-valued arguments in {counts['match']} matching signatures, "
          f"{counts['mismatch']} sort differences, {counts['different']} different arities, "
          f"{counts['empty']} with no direct sorts")

    # An extra carrier or a curried result can introduce other arguments.
    # Look for the source sequence in order and expose omissions for review.
    expanded = Counter()
    for n in sorted(paired):
        a = rocq[n].families
        b = lean[aliases[n]].expanded
        if b is None:
            raise ValueError(f"missing reducible sort data for {n}")
        remaining = iter(b)
        if a == b:
            expanded["same"] += 1
        elif not a:
            expanded["only_lean"] += 1
        elif all(x in remaining for x in a):
            expanded["subsequence"] += 1
        else:
            expanded["missing"] += 1
            print(f"Missing family or different order {n} {a} -> {aliases[n]} {b}")
    print(f"After expanding Lean abbreviations, {expanded['same']} equal lists, "
          f"{expanded['subsequence']} nonempty proper subsequences, "
          f"{expanded['only_lean']} only in Lean, {expanded['missing']} unaligned")


def resolve(expected, rocq, lean, owner, kinds):
    aliases, reverse = {}, {}
    for n, decl in lean.items():
        if not n.startswith(PREFIX):
            continue
        key = n.removeprefix("Rocq.")
        if len(decl.body) != 1 or owner[n] != expected.get(key):
            raise ValueError(f"check alias {n} in {owner[n]}")
        target, = decl.body
        if owner[target] != owner[n]:
            print(f"Shared declaration {key} -> {target} from {owner[target]}")
        unique(aliases, key, target)
        unique(reverse, target, key)
        if target.startswith("_private."):
            print("Private translation", key, target)
    if expected.keys() != aliases.keys():
        raise ValueError(f"rebuild Lean, missing aliases {sorted(expected.keys() - aliases.keys())}")
    paired = aliases.keys() & rocq.keys()
    print(f"{len(paired)} compiled pairs, {len(aliases) - len(paired)} aliases without a Rocq body")
    for key in sorted(aliases.keys() - paired):
        if kinds.get(key) != "abbrev" and not key.endswith(".compiler.compiler.r2a_compile"):
            print("Missing Rocq declaration", key)
    for label in ("Ind", "Ctor", "Axiom"):
        keys = {key for key in rocq if rocq[key].kind == label}
        print(f"Paired {label} {len(keys & paired)}/{len(keys)}")
    check_sorts(paired, aliases, rocq, lean)
    sealed = {key for key in paired if rocq[key].kind == "Qed"}
    exposed = {key for key in sealed if lean[aliases[key]].kind not in {"opaque", "theorem"}}
    print(f"Opaque in Lean {len(sealed - exposed)}/{len(sealed)} paired Rocq Qed declarations")
    for key in sorted(exposed):
        print("Exposed proof", key, aliases[key])

    # Recursors and obligations of a paired parent are accounted for
    # separately. No unpaired user declaration is silently discarded.
    recursors, obligations = 0, 0
    for key in sorted(rocq.keys() - paired):
        rec = re.fullmatch(r"(.+)_(?:s?ind|s?rec|s?rect)", key)
        proof = re.fullmatch(r"(.+)_obligation_[0-9]+", key)
        if rec and rec[1] in paired and rocq[rec[1]].kind == "Ind":
            recursors += 1
        elif proof and proof[1] in paired:
            obligations += 1
        else:
            print(f"Unpaired {rocq[key].kind} {key}")
    print(f"Generated for paired parents, {recursors} eliminators and {obligations} obligations")
    return aliases, reverse, paired


def frontier(graph, names, start, paired):
    """Collect the first paired name on each path through the proof body."""
    pending = list(start)
    seen, found = set(), set()
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        seen.add(n)
        key = names.get(n, n)
        if key in paired:
            found.add(key)
        elif n in graph:
            pending.extend(graph[n].body)
    return found


def reachable(graph, start):
    """Follow the bodies of paired declarations as well as helpers."""
    pending, seen = [start], set()
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        seen.add(n)
        if n in graph:
            pending.extend(graph[n].body)
    return seen


def report(rocq, lean, kinds, aliases, reverse, paired, args):
    proofs = {n for n in paired if kinds.get(n) == "prf"}
    data = {n for n in paired if kinds.get(n) in {"def", "inst"}}
    if not proofs or not data:
        raise ValueError("missing paired proofs or data")
    if args.show is not None and args.show not in paired:
        raise ValueError(f"no compiled pair named {args.show!r}")
    anonymous = {n for n in paired if re.search(r"_instance_[0-9]+$", n)}
    extras = Counter()
    for label, roots in [("Proofs", proofs), ("Definitions and instances", data),
                         ("Generated instance names", anonymous)]:
        counts = Counter()
        for n in sorted(roots):
            a = (frontier(rocq, {}, rocq[n].body, paired) & proofs) - {n}
            b = (frontier(lean, reverse, lean[aliases[n]].body, paired) & proofs) - {n}
            counts.update(total=len(a), shared=len(a & b), extra=len(b - a))
            if not args.extra and args.show is not None and n != args.show:
                continue
            for use in sorted(a - b):
                print(f"Only in Rocq body {n} -> {use}")
            if args.extra and b - a:
                indirect = reachable(rocq, n)
                for use in sorted(b - a):
                    if use in {"dimsum.core.iris.mono_ord.min_ord_ra_mixin",
                               "dimsum.core.iris.mono_ord.min_ord_ucmra_mixin"}:
                        category = "carrier laws"
                    elif use in indirect:
                        category = "indirect in Rocq"
                    else:
                        category = use.rsplit(".", 1)[0]
                    extras[category] += 1
                    print(f"Only in Lean body {n} -> {use} ({category})")
        print(f"{label} ({len(roots)}), {counts['shared']}/{counts['total']} shared lemma uses, "
              f"{counts['extra']} more in Lean")
    for label, count in sorted(extras.items()):
        print(f"Additional uses {count:3} {label}")
    # Following named instances as well as helpers reveals dependencies
    # introduced by setoid rewriting or bundled algebra structures.
    for n in sorted(paired):
        if not args.extra and n != args.show:
            continue
        a = (reachable(rocq, n) & proofs) - {n}
        b = {reverse[d] for d in reachable(lean, aliases[n]) if d in reverse}
        b = (b & proofs) - {n}
        if n == args.show or a - b:
            print(f"Reachable proofs {n}, {len(a & b)}/{len(a)} shared, {len(b - a)} more in Lean")
        if n == args.show:
            for dep in sorted(a - b):
                print(f"  only reachable in Rocq {dep}")
    if args.show:
        n = args.show
        print(f"{n} [{rocq[n].kind}] -> {aliases[n]} [{lean[aliases[n]].kind}]")
        print(f"  sort-valued arguments Rocq {rocq[n].families}, Lean {lean[aliases[n]].families}")
        print(f"  after expanding Lean abbreviations {lean[aliases[n]].expanded}")
        for field in ("signature", "body"):
            a = frontier(rocq, {}, getattr(rocq[n], field), paired) - {n}
            b = frontier(lean, reverse, getattr(lean[aliases[n]], field), paired) - {n}
            for dep in sorted(a | b):
                side = "both" if dep in a & b else "Rocq" if dep in a else "Lean"
                print(f"  {field} {side} {kinds.get(dep, '-')} {dep} -> {aliases[dep]}")


def check_public(aliases, lean, work):
    table = work / "public.tsv"
    table.write_text("".join(f"{lean[t].kind}\t{t}\n" for t in sorted(aliases.values())))
    run(["lake", "--no-cache", "env", "lean", "review/Public.lean"], cwd=ROOT, check=True,
        env=dict(os.environ, DIMSUM_PUBLIC=str(table)))


def check_rocq(files, work):
    print(f"Replaying {len(files)} Rocq modules and their dependencies", flush=True)
    run(["rocq", "check", "-silent", "-o", *loadpath(files), *files], cwd=work, check=True)


def show_assumptions(files, work, name, target):
    """Use the two systems' assumption queries on a validated, compiled pair."""
    commands = [f"Require {m}." for m in files]
    commands.append(f"Print Assumptions {name}.")
    (work / "Assumptions.v").write_text("\n".join(commands) + "\n")
    print(f"Rocq assumptions of {name}", flush=True)
    run(["rocq", "compile", "-q", *loadpath(files), "Assumptions.v"], cwd=work, check=True)
    # Quote each component so Lean keywords resolve as in Public.lean.
    qualified = ".".join(f"«{part}»" for part in target.split("."))
    print(f"Lean axioms of {target}", flush=True)
    run(["lake", "--no-cache", "env", "lean", "--stdin"], cwd=ROOT, check=True,
        input=f"import DimSum\n#print axioms {qualified}\n", text=True)


def check_clients(files, work):
    inputs = {p.stem for p in HERE.glob("*.v")}
    outputs = {p.stem for p in HERE.glob("*.lean")} - {"Dependencies", "Public"}
    if not inputs or inputs != outputs:
        raise ValueError(f"check the paired review clients {sorted(inputs ^ outputs)}")
    for name in sorted(inputs):
        client = HERE / f"{name}.v"
        peer = client.with_suffix(".lean")
        print(f"Checking {client.stem} in Rocq and Lean", flush=True)
        run(["rocq", "compile", "-q", *loadpath(files), "-o",
             work / client.with_suffix(".vo").name, client], cwd=work, check=True)
        run(["lake", "--no-cache", "env", "lean", peer], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="root of a compiled DimSum checkout")
    parser.add_argument("--show", metavar="ROCQ_NAME",
                        help="references, reachable proofs and assumptions for this qualified Rocq name")
    parser.add_argument("--rocq-check", action="store_true",
                        help="replay the active modules and their dependencies with rocq check")
    parser.add_argument("--extra", action="store_true",
                        help="list additional Lean lemma uses and compare reachable proofs for all pairs")
    parser.add_argument("--programs", action="store_true", help="compare example program bodies")
    parser.add_argument("--clients", action="store_true", help="compile paired client examples")
    parser.add_argument("--trust", action="store_true", help="run the Lean axiom report as well")
    args = parser.parse_args()
    files = inventory(args.source.resolve())
    kinds, expected, modules, imports, exports = scan(files)
    if args.show is not None and args.show not in expected:
        parser.error(f"no source alias named {args.show!r}")
    with TemporaryDirectory(prefix="dimsum-review-", dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        os.environ["TMPDIR"] = tmp
        if args.rocq_check:
            check_rocq(files, work)
        query(files, work, args.programs)
        rocq, lean, deps, owner = load(work)
        check_imports(modules, deps, imports, exports)
        aliases, reverse, paired = resolve(expected, rocq, lean, owner, kinds)
        check_public(aliases, lean, work)
        report(rocq, lean, kinds, aliases, reverse, paired, args)
        if args.show:
            show_assumptions(files, work, args.show, aliases[args.show])
        if args.programs:
            sys.dont_write_bytecode = True
            import programs
            programs.verify(ROOT, work, aliases, args.show)
        if args.clients:
            check_clients(files, work)
        if args.trust:
            run(["lake", "--no-cache", "env", "lean", "AxiomReport.lean"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
