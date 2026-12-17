"""All sixteen two-bit functions from old Octet admissions, on one Rule 30 cone."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.forward_loom.octet.forward_loom_octet import DELTA, TICKS, board
from research.general.orbits.orbits import sample


# Bit 2*A+F is the output. Instructions specify four intervening pins and a tick.
LAG = (0, 3, 9, 1, 3, 2, 2, 4, 4, 2, 2, 6, 1, 3, 5, 0)
CONTROL = (0, 13, 2, 13, 4, 2, 13, 0, 13, 12, 0, 0, 0, 0, 4, 2)
NAMES = ("zero", "NOR", "!A & F", "!A", "A & !F", "!F", "XOR", "NAND",
         "AND", "XNOR", "F", "A -> F", "A", "F -> A", "OR", "one")


@dataclass(frozen=True)
class Gate:
    opcode: int
    a: int
    f: int
    time: int
    site: int
    answer: int


def program(operations):
    rows = list(operations)
    if not rows:
        raise ValueError("use at least one gate")
    pins = "0"
    for op, a, f in rows:
        if op not in range(16) or a not in (0, 1) or f not in (0, 1):
            raise ValueError("expected a four-bit opcode and two bits")
        pins += f"{a}{CONTROL[op]:04b}{f}"
    pins += "101"
    masks = "".join(str(int(u != v)) for u, v in zip(pins, pins[1:]))
    return pins, masks


def replay(operations, *, backend="auto", right="0"):
    """Read each operation on one trajectory, with no changes after loading."""
    rows = list(operations)
    pins, masks = program(rows)
    x = board(0, masks, backend=backend, right=right)
    windows = [(TICKS*k, DELTA*k, 1) for k in range(len(pins))]
    for i, (op, a, f) in enumerate(rows):
        k = 1+6*i
        windows.append((TICKS*k+70+LAG[op], DELTA*k-18, 1))
    ordered = sorted(windows)
    name, raw = sample(x, ordered, backend)
    data = dict(zip(ordered, map(int, raw)))
    if "".join(str(data[w]) for w in windows[:len(pins)]) != pins:
        raise AssertionError("admission stream")
    gates = []
    for (op, a, f), w in zip(rows, windows[len(pins):]):
        actual = data[w]
        if actual != op >> (2*a+f) & 1:
            raise AssertionError(("gate", op, a, f, actual))
        gates.append(Gate(op, a, f, w[0], w[1], actual))
    return name, tuple(gates)


def contact(a, f, *, u=None, v=None, backend="auto"):
    """NAND contact. Optional replacements touch only two physical inlet wires."""
    _, masks = program([(7, a, f)])
    x = board(0, masks, backend=backend)
    if u is None:
        u = a
    if v is None:
        v = f
    if u not in (0, 1) or v not in (0, 1):
        raise ValueError("expected two replacement bits")
    tick, j = 80, -26
    changes = []
    if a != u:
        changes.append((tick, j+1))
    if f != v:
        changes.append((tick+1, j-1))
    windows = [(10, -8, 1), (60, -48, 1), (tick, j+1, 1), (tick+1, j-1, 1),
               (tick+1, j, 1), (tick+2, j, 1), (tick+4, j, 1)]
    name, raw = sample(x, windows, backend, flips=changes)
    values = tuple(map(int, raw))
    if values != (a, f, 1-a, 1-f, u, v, 1-u*v):
        raise AssertionError(("NAND", values))
    return name, values[4:]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--nand", nargs=2, type=int, choices=(0, 1), metavar=("A", "F"))
    parser.add_argument("--replace", nargs=2, type=int, choices=(0, 1), metavar=("U", "V"))
    args = parser.parse_args()
    if args.nand:
        u, v = args.replace or args.nand
        name, trace = contact(*args.nand, u=u, v=v)
        print(f"{name}, site -26 on ticks 81, 82, 84")
        print("A F NAND")
        print(*trace)
        return
    if args.replace:
        parser.error("--replace requires --nand")
    name, gates = replay(product(range(16), range(2), range(2)))
    print(f"{name}, {len(gates)} gates, one trajectory")
    print("gate       00 01 10 11")
    for i, label in enumerate(NAMES):
        print(f"{label:9}", *(f"{g.answer:2}" for g in gates[4*i:4*i+4]))


if __name__ == "__main__":
    main()
