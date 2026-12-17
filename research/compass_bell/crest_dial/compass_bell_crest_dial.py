"""Compare two bit streams at a fixed Rule 30 station with passive readout."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.xor.compass_bell_aperture_xor import program, TEXT
from research.compass_bell.crest_scope.compass_bell_crest_scope import sweep
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch.program.watch_program import WALL
from research.watch.store.watch_store import left_cone


def board(tests, w):
    if not tests:
        raise ValueError("supply a nonempty list of pairs")
    ops = program((a, b, 4) for a, b in tests)
    width = 6200*len(tests)+930
    west = left_cone(ops, width)[::-1].translate(TEXT).decode()
    register = f"{53 << 1:013b}"[::-1]
    archive = "".join(x+"1" for x in binary(w))+"00"
    return Row(west+register+archive, 1-width, WALL.translate(TEXT).decode(), "10")


def radius(n, d):
    return 16+2*n+2000*d


def recover(window):
    """Recover an archive and clock without a size, comparison stream or age hint."""
    r = len(binary(window))//2
    if len(window) != 2*r+1:
        raise ValueError("centered odd-width window required")
    x = int(window[r:][::-1], 2)
    d = 0
    while r >= 2:
        if x & 4:
            out = []
            for i in range(14, r-1, 2):
                if not (x >> (i+1) & 1):
                    return "".join(out), d
                out.append(str(x >> i & 1))
            return None
        for _ in range(400):
            x = sweep(x, r)
            if x is None:
                return None
            r -= 5
        d += 1
    return None


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    operands: tuple
    first: int | None
    recovered: tuple


def replay(tests, w, depth=0, backend="auto"):
    if depth < 0:
        raise ValueError("negative depth")
    row = board(tests, w)
    through = 400*max(len(tests)+1, depth)
    windows = [(t, -1, 4) for t in range(through+1)]
    for d in range(depth+1):
        r = radius(len(w), d)
        windows[400*d] = (400*d, -r, 2*r+1)
    mode, rows = sample(row, windows, backend)
    saved = {}
    for d in range(depth+1):
        saved[d] = view = rows[400*d]
        r = len(view)//2
        rows[400*d] = view[r-1:r+3]
    first = next((t for t, x in enumerate(rows) if x[1:3] == "01"), None)
    records = []
    expected = None
    for d, (a, b) in enumerate(tests):
        t = 400*d+300
        meet = rows[t-4*b]
        raw = (int(meet[3]), int(meet[0]), int(rows[t][3]))
        if raw != (a, b, a ^ b):
            raise AssertionError(("operands", t, raw))
        records.append(raw)
        if a != b:
            expected = t+1
            break
    if expected != first:
        raise AssertionError(("first", first, expected))
    decoded = []
    for d, view in saved.items():
        if first is not None and first < 400*d:
            break
        if rows[400*d][3] != str(int(d == 0)):
            raise AssertionError(("age", d))
        result = recover(view)
        if result != (w, d):
            raise AssertionError(("readout", d, result))
        r = len(view)//2
        for short in (0, 1, 2, 13, r//2, r-1):
            got = recover(view[r-short:r+short+1])
            if got not in (None, result):
                raise AssertionError(("short read", d, short, got))
        decoded.append(result)
    return Result(mode, len(row.data), tuple(records), first, tuple(decoded))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", help="first operand, earliest digit first")
    parser.add_argument("b", help="second operand, earliest digit first")
    parser.add_argument("--archive", default="101010")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.a) != len(args.b):
        parser.error("supply the same number of digits")
    stream = list(zip(map(int, binary(args.a)), map(int, binary(args.b))))
    print(replay(stream, args.archive, args.depth, args.backend))
