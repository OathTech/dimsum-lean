"""Translate closed Rocq example data to equality checks for the Lean kernel."""

import re
from subprocess import run


def parse(expr):
    """Read applications and de Bruijn indices emitted by dependencies.ml."""
    stack = [[]]
    for word in re.findall(r"[()]|[^()\s]+", expr):
        if word == "(":
            stack.append([])
        elif word == ")":
            term = tuple(stack.pop())
            if len(term) < 2:
                raise ValueError(f"bad application {term}")
            stack[-1].append(term)
        else:
            stack[-1].append(word)
    (term,), = stack
    return term


DATA = "Corelib.Init.Datatypes."
NUM = "Corelib.Numbers.BinNums."
STR = "Stdlib.Strings.String."
REC = "dimsum.examples.rec."


def positive(t):
    if t == NUM + "xH":
        return 1
    f, x = t
    return 2 * positive(x) + {NUM + "xO": 0, NUM + "xI": 1}[f]


def identifier(t):
    raw = []
    while t != STR + "EmptyString":
        f, (ascii_, *bits), t = t
        if f != STR + "String" or ascii_ != "Stdlib.Strings.Ascii.Ascii" or len(bits) != 8:
            raise ValueError("bad byte string")
        raw.append(sum({DATA + "false": 0, DATA + "true": 1}[b] << i for i, b in enumerate(bits)))
    if all(32 <= b < 127 and b not in (34, 92) for b in raw):
        return f'(DimSum.Ident.ofString "{bytes(raw).decode("ascii")}")'
    return f"({raw} : DimSum.Ident)"


def translate(t, names, depth=0):
    """Handle only the term forms used by these examples."""
    def sub(e):
        return translate(e, names, depth)

    if isinstance(t, str) and t.startswith("#"):
        index = depth - int(t[1:])
        if not 0 <= index < depth:
            raise ValueError(f"unbound variable {t}")
        return f"x{index}"
    f, *args = (t,) if isinstance(t, str) else t
    if f == "fun":
        body, = args
        result = translate(body, names, depth + 1)
        binder = f"x{depth}" if f"x{depth}" in result else "_"
        return f"(fun {binder} => {result})"
    if f in (STR + "EmptyString", STR + "String"):
        return identifier(t)
    if f in (NUM + "Z0", DATA + "true", DATA + "false", DATA + "O") and args:
        raise ValueError(f"unexpected arguments for {f}")
    if f == NUM + "Z0":
        return "(0 : Int)"
    if f in (NUM + "Zpos", NUM + "Zneg"):
        x, = args
        return f"({positive(x) * (1 if f == NUM + 'Zpos' else -1)} : Int)"
    if f in (DATA + "true", DATA + "false"):
        return f.removeprefix(DATA)
    if f == DATA + "O":
        return "(0 : Nat)"
    if f == DATA + "S":
        x, = args
        return f"(Nat.succ {sub(x)})"
    if f in (DATA + "nil", DATA + "cons"):
        xs = []
        while isinstance(t, tuple) and t[0] == DATA + "cons":
            _, _, a, t = t
            xs.append(sub(a))
        literal = "[" + ", ".join(xs) + "]"
        if isinstance(t, tuple) and t[0] == DATA + "nil":
            _, _ = t
            return literal
        if not xs:
            raise ValueError(f"malformed list {t}")
        return f"({literal} ++ {sub(t)})"
    if f == DATA + "pair":
        _, _, a, b = args
        return f"({sub(a)}, {sub(b)})"
    if f == DATA + "id":
        _, = args
        return "id"
    if f == DATA + "length":
        _, xs = args
        return f"(List.length {sub(xs)})"
    if f == DATA + "app":
        _, a, b = args
        return f"({sub(a)} ++ {sub(b)})"
    if f in ("Stdlib.ZArith.BinInt.Z.add", "Stdlib.ZArith.BinInt.Z.sub"):
        x, y = args
        return f"(Int.{f.split('.')[-1]} {sub(x)} {sub(y)})"
    if f == "Stdlib.ZArith.BinInt.Z.opp":
        x, = args
        return f"(-{sub(x)})"
    if f == "Stdlib.ZArith.BinInt.Z.of_nat":
        x, = args
        return f"(Int.ofNat {sub(x)})"
    if f == "stdpp.base.insert":
        _, _, _, _, key, value, rest = args
        return f"(<[{sub(key)} := {sub(value)} ]> {sub(rest)})"
    if f == "stdpp.base.empty":
        _, _ = args
        return "∅"
    if f == "stdpp.base.singleton":
        _, _, _, x = args
        return "{" + sub(x) + "}"
    if f == "stdpp.base.union":
        typ, _, a, b = args
        op = {"stdpp.gmap.gmap": "∪ₘ", "stdpp.gmap.gset": "∪"}[typ[0]]
        return f"({sub(a)} {op} {sub(b)})"
    if f == "stdpp.base.lookup_total":
        _, _, _, _, k, m = args
        return f"({sub(m)} !!! {sub(k)})"
    if f == "stdpp.base.dom":
        op = "(FiniteMap.dom_set : GMap Int asm_instr → GSet Int)"
        if len(args) == 3:
            return op
        _, _, _, m = args
        return f"({op} {sub(m)})"
    if f == "stdpp.base.mjoin":
        _, _, _, xs = args
        return f"(List.flatten {sub(xs)})"
    if f == "stdpp.list_monad.list.imap":
        _, _, fn, xs = args
        return f"(List.mapIdx {sub(fn)} {sub(xs)})"
    if f == "Corelib.ssr.ssreflect.locked":
        if len(args) not in (2, 3):
            raise ValueError(f"unexpected arguments for {f}")
        return "(locked " + " ".join(map(sub, args[1:])) + ")"
    if f not in names:
        raise ValueError(f"unsupported example head {f}")
    if args and args[0] == REC + "default_rec_label_params":
        args = args[1:]
    if f == REC + "Build_fndef":
        # Lean recomputes the proof of static syntax.
        a, s, v, body, _ = args
        return f"⟨{sub(a)}, {sub(s)}, {sub(v)}, {sub(body)}, rfl⟩"
    if not args:
        return names[f]
    return "(" + names[f] + " " + " ".join(map(sub, args)) + ")"


PRELUDE = """module

import DimSum
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap
attribute [local instance] default_rec_label_params
attribute [local cbv_eval] Memmove.alloc_saved

private theorem emitted {m : GMap Ident Int} {z : Int} {f : FnDef} {ok} {ins : List DeepAsmInstr}
    (h : compile m z f = CSuccess ins) : r2a_compile m z f ok = ins :=
  CompilerSuccess.CSuccess.inj ((r2a_compile_success m z f ok).symm.trans h)
"""


def checks(data, aliases, show):
    examples = [PRELUDE]
    for n, rhs in sorted(data.items()):
        proof = "by with_unfolding_all rfl"
        if rhs[0] == "dimsum.examples.asm.deep_to_asm_instrs":
            _, addr, _ = rhs
            base = translate(addr, aliases)
            proof = (f"by\n  unfold {aliases[n]}\n  refine congrArg (deep_to_asm_instrs {base}) ?_\n"
                     "  first | apply emitted; unfold compile; cbv | rfl")
        goal = f"example : {aliases[n]} = {translate(rhs, aliases)} := {proof}"
        examples.append(f"-- {n}\n{goal}\n")
        if n == show:
            print(goal)
    return "\n".join(examples)


def verify(root, work, aliases, show):
    programs = {}
    with (work / "programs.tsv").open() as stream:
        for row in stream:
            n, term = row.split("\t")
            if n in programs:
                raise ValueError(f"duplicate program {n}")
            programs[n] = parse(term)
    if len(programs) != 135:
        raise ValueError(f"expected 135 program and data definitions at be5a4cc, got {len(programs)}")
    client = work / "CheckPrograms.lean"
    client.write_text(checks(programs, aliases, show))
    run(["lake", "--no-cache", "env", "lean", client], cwd=root, check=True)
    print(f"Lean checked {len(programs)} equalities against compiled Rocq program data")
