"""Find an affine layout from an ordinary two-counter program using linear arithmetic."""

from argparse import ArgumentParser
import json
from itertools import product

import z3

from research.two.affine.two_affine import (CHOICE, DEBIT, GRID, KEEP, Form, Instruction, Frame, Shape, Update, _validate,
                        check, natural, slot, synthesize)

CREDIT = Update(1, 1, 1)
UPDATES = (KEEP, DEBIT, CREDIT)


def _lookup(selector, values):
    result = values[-1]
    for i in reversed(range(len(values)-1)):
        result = z3.If(selector == i, values[i], result)
    return result


def _transform(index, bank, choices, coefficient):
    # Every possible bank value is concrete at a grid point. Distribute
    # multiplication over the finite choice to stay in linear arithmetic.
    return _lookup(index, [coefficient*u.run(bank) for u in choices])


def find(program, period, entries=(0,), *, updates=UPDATES, timeout_ms=None):
    """Return a checked plan with identity readout at the requested entries.

    All nonnegative frame coefficients are allowed. Updates are independently
    selected from the finite menu at each phase. None means unsatisfiable
    for this period and menu. An inconclusive solver call raises RuntimeError.
    """
    natural(period, *entries)
    if not period or len(entries) not in (1, 2) or not updates:
        raise ValueError("expected a positive period, one or two entries and an update menu")
    if not program or max(entries) >= len(program):
        raise ValueError("entry outside program")
    _validate(program, [Shape((Frame(0), Frame(0)))])
    solver = z3.SolverFor("QF_LIA")
    if timeout_ms is not None:
        natural(timeout_ms)
        solver.set(timeout=timeout_ms)
    phases = range(period)

    def bounded(name, size):
        v = z3.Int(name)
        solver.add(v >= 0, v < size)
        return v

    def form(name):
        terms = [z3.Int(name+s) for s in ("c", "a", "b")]
        solver.add(*(v >= 0 for v in terms))
        return terms

    ux = [bounded(f"ux{i}", len(updates)) for i in phases]
    uy = [bounded(f"uy{i}", len(updates)) for i in phases]
    pc, x, y, enabled, route = {}, {}, {}, {}, {}
    for i, q in product(phases, range(2)):
        tag = f"{i}_{q}_"
        pc[i, q] = bounded("pc"+tag, len(program))
        x[i, q], y[i, q] = form("X"+tag), form("Y"+tag)
        if i == 0 and q < len(entries):
            solver.add(pc[i, q] == entries[q])
            for terms, values in ((x[i, q], (0, 1, 0)), (y[i, q], (0, 0, 1))):
                solver.add(*(a == b for a, b in zip(terms, values)))
    for i in range(1, period):
        # Renaming the two trits within a phase preserves feasibility.
        solver.add(pc[i, 0] <= pc[i, 1])
    for i, s in product(phases, range(8)):
        enabled[i, s] = z3.Bool(f"guard{i}_{s}")
        route[i, s] = bounded(f"exit{i}_{s}", 3)
        if i == 0 and s % 2 < len(entries):
            solver.add(enabled[i, s])

    def read(terms, a, b):
        return terms[0]+terms[1]*a+terms[2]*b

    def moved(terms, i, a, b):
        return (terms[0] + _transform(ux[i], a, updates, terms[1])
                + _transform(uy[i], b, updates, terms[2]))

    def flag(u, a):
        return z3.Or([u == k for k, update in enumerate(updates) if update.run(a) > 0])

    def kind(label, op):
        return z3.Or([label == j for j, entry in enumerate(program) if entry.kind == op])

    for i, q in product(phases, range(2)):
        j = (i+1) % period
        label = pc[i, q]
        plus_x, plus_y = kind(label, "incX"), kind(label, "incY")
        sub_x, sub_y = kind(label, "decX"), kind(label, "decY")
        yes = _lookup(label, [e.positive for e in program])
        no = _lookup(label, [e.zero for e in program])
        for a, b in GRID:
            s = slot(q, a, b)
            r = route[i, s]
            vx, vy = read(x[i, q], a, b), read(y[i, q], a, b)
            zero = z3.Or(z3.And(sub_x, vx == 0), z3.And(sub_y, vy == 0))
            after = z3.If(zero, no, yes)
            dx = z3.If(plus_x, 1, z3.If(z3.And(sub_x, vx > 0), -1, 0))
            dy = z3.If(plus_y, 1, z3.If(z3.And(sub_y, vy > 0), -1, 0))
            choices = [z3.And(r == 2, kind(after, "halt"))]
            fa, fb = flag(ux[i], a), flag(uy[i], b)
            for t in range(2):
                allowed = z3.If(fa, z3.If(fb, enabled[j, 6+t], enabled[j, 4+t]),
                                z3.If(fb, enabled[j, 2+t], enabled[j, t]))
                choices.append(z3.And(r == t, after == pc[j, t], allowed,
                                      vx+dx == moved(x[j, t], i, a, b),
                                      vy+dy == moved(y[j, t], i, a, b)))
            solver.add(z3.Implies(enabled[i, s],
                                  z3.And(z3.Not(kind(label, "halt")), z3.Or(choices))))
    result = solver.check()
    if result == z3.unsat:
        return None
    if result != z3.sat:
        raise RuntimeError(solver.reason_unknown())
    model = solver.model()

    def value(term):
        return model.eval(term, model_completion=True).as_long()

    def frame(i, q):
        return Frame(value(pc[i, q]), Form(*map(value, x[i, q])), Form(*map(value, y[i, q])))

    shapes = tuple(Shape((frame(i, 0), frame(i, 1)), updates[value(ux[i])], updates[value(uy[i])])
                   for i in phases)
    # Discard the SMT guard and routing. Reconstruct them by finite pruning.
    plan = synthesize(program, shapes)
    if check(program, plan) is not None:
        raise AssertionError("invalid certificate")
    for q, start in enumerate(entries):
        if plan[0].shape.frames[q] != Frame(start) or not all(plan[0].enabled[q::2]):
            raise AssertionError("missing required entry")
    return plan


def parse_program(rows):
    """Read a zero-based list of instructions. DEC targets are positive first."""
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected a nonempty array of instructions")
    arity = {"halt": 0, "incX": 1, "incY": 1, "decX": 2, "decY": 2}
    program = []
    for i, row in enumerate(rows):
        if not (isinstance(row, list) and row and isinstance(row[0], str)
                and row[0] in arity and len(row) == 1+arity[row[0]]):
            raise ValueError(f"invalid instruction at label {i}")
        program.append(Instruction(*row))
    _validate(program, [Shape((Frame(0), Frame(0)))])
    return tuple(program)


def emit(program, plan, entries, *, short=False):
    """Produce a Lean certificate for all natural inputs to every requested entry."""
    if check(program, plan) is not None:
        raise ValueError("invalid certificate")
    natural(*entries)
    if len(entries) not in (1, 2):
        raise ValueError("expected one or two entries")
    for q, start in enumerate(entries):
        if plan[0].shape.frames[q] != Frame(start) or not all(plan[0].enabled[q::2]):
            raise ValueError("invalid initial frame")

    n, period = len(program), len(plan)
    d = period-1

    def branch(i, length):
        return str(i) if i < length-1 else "_"

    def triple(a):
        return f"⟨{a.base},{a.x},{a.y}⟩"

    def frame(f):
        return f"⟨{f.pc},{triple(f.x)},{triple(f.y)}⟩"

    def update(u):
        return f"⟨{u.base},{u.jump},{u.rate}⟩"

    def fan(values):
        return "⟨"+",".join(map(str, values))+"⟩"

    module = "TwoAffineBrief" if short else "TwoAffineSim"
    prefix = "Brief." if short else ""
    lines = [f"""import Rule30.{module}

namespace Rule30.Two.Affine.Found
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def source (i : Fin {n}) : Instr (Fin {n}) :=
  match i.val with"""]
    for i, (op, yes, no) in enumerate(program):
        args = "" if op == "halt" else f" {yes}"
        if op.startswith("dec"):
            args += f" {no}"
        lines.append(f"  | {branch(i, n)} => .{op}{args}")
    lines.append(f"""
def card (x y : Frame (Fin {n})) (u v : Update) (lo hi : PairTest.Fan) (mask : Nat) :
    Layout (Fin {n}) where
  frame q := if q=0 then x else y
  ux := u
  uy := v
  dispatch a := if a then hi else lo
  guard q a b := mask.testBit ((if a then 4 else 0)+(if b then 2 else 0)+q.val)

def result (j : Fin {period}) : Layout (Fin {n}) :=
  match j.val with""")
    for i, p in enumerate(plan):
        f, g = p.shape.frames
        mask = sum(int(e) << s for s, e in enumerate(p.enabled))
        lines.append(f"  | {branch(i, period)} => card {frame(f)} {frame(g)}")
        lines.append(f"      {update(p.shape.ux)} {update(p.shape.uy)} "
                     f"{fan(p.exits[:4])} {fan(p.exits[4:])} {mask}")
    lines.append(f"""
theorem valid : Valid source (d:={d}) result := by decide +kernel""")
    for q, start in enumerate(entries):
        lines.append(f"""
theorem entry{q} (a b : Nat) :
    Halts (step source) (stopped source) ⟨{start},a,b⟩ ↔
      PairTest.watch.eventually (({prefix}code (d:={d}) result {q}).row (Schedule.input a b)) := by
  have e : ((phase (d:={d}) result 0).frame {q}).atBank a b=⟨{start},a,b⟩ := by
    change (⟨{start},0+1*a+0*b,0+0*a+1*b⟩ : Config (Fin {n}))=_
    simp
  rw [←e]
  apply {prefix}correct valid
  refine ⟨by decide,?_⟩
  cases pos a <;> cases pos b <;> rfl""")
    lines.append("\nend Rule30.Two.Affine.Found")
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("period", type=int, nargs="?", default=6)
    parser.add_argument("--timeout", type=int, help="solver timeout in milliseconds")
    parser.add_argument("--program", type=str, help="JSON array of instructions")
    parser.add_argument("--entry", type=int, action="append", help="one or two starting labels")
    parser.add_argument("--lean", action="store_true", help="emit a Lean certificate")
    parser.add_argument("--short", action="store_true", help="target 11-key instructions with --lean")
    args = parser.parse_args()
    if args.short and not args.lean:
        parser.error("--short needs --lean")
    try:
        program = parse_program(json.loads(args.program)) if args.program is not None else CHOICE
        entries = args.entry or ((0, 1) if args.program is None else (0,))
        plan = find(program, args.period, entries, timeout_ms=args.timeout)
    except (ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    if plan is None:
        parser.exit(1, "no layout at this period with hold, debit and credit\n")
    if args.lean:
        print(emit(program, plan, entries, short=args.short))
        return
    for i, phase in enumerate(plan):
        print(i, phase.shape)
        print("  ", "".join(str(r) if e else "-" for r, e in zip(phase.exits, phase.enabled)))


if __name__ == "__main__":
    main()
