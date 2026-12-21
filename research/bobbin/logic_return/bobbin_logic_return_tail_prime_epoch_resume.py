"""Use the released Epoch word in a second 24-tick operation.

The ordinary run samples every possible contact on the literal-input
board. Only the optional diagnostic replay changes a generated cell.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import (
    FIELDS, Q, _piece, advance,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch import (
    HALF, HALF_LEAD,
)
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.grid_revisit.grid_revisit_visit_quad_meet import FENCE
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup.weighted import launch
from research.general.orbits.orbits import sample

# A preceding Q pulse shifts the contact. In either case precisely one
# register bit changes between the two front words at equal quotient.
FRONT = ("20020201", "20020200")
COMMAND = ("222121220122001220122012", "020212012122121212120020")
CODE = (6, 13, 0, 11, 14, 5, 8, 3, 7, 12, 1, 10, 15, 4, 9, 2)
# First index chooses a 24-trit boundary history. The second is the
# previously stored low digit. Natural runs use equal indices.
UPDATE = (
    ((7, 0, 1, 6, 3, 4, 5, 2), (1, 2, 7, 4, 5, 6, 3, 0)),
    ((0, 7, 6, 1, 4, 3, 2, 5), (2, 1, 4, 7, 6, 5, 0, 3)),
)


def verify():
    """Check continuation-independent marker transfer and all four tables."""
    x, mid = advance(4, FENCE)
    y, end = advance(0, mid)
    if (x, y) != (3, 1):
        raise AssertionError("unexpected pulse gain")
    for b, op in enumerate(COMMAND):
        src = tuple(map(int, Q*b+end))
        out = "".join(map(str, _piece(14, 6248, src)))
        if not out.startswith(HALF_LEAD+FRONT[b]+op+"20"):
            raise AssertionError((b, out))
        for c, row in enumerate(UPDATE[b]):
            for u, v in enumerate(row):
                before = CODE[8*c+u]
                after = feed(before, op) & 15
                if after != CODE[8*c+v]:
                    raise AssertionError((b, c, u, after))
                ready = feed(after, "20")
                if (ready >> 2) & 1 != 1-c or bool(ready & 12) != toggles(c, u):
                    raise AssertionError((b, c, u, ready))


def toggles(c, u):
    """The transition of the fifth register cell 27 ticks after release."""
    return not c or ((u >> 1) & 1) == ((u >> 2) & 1)


def payload(width, seed=0):
    """Prepare a finite register with four clear low bits."""
    if width < 5 or not 0 <= seed < (1 << width) or seed & 15:
        raise ValueError("need at least five cells and four clear low bits")
    prefix = "".join(f"{z:0{w}b}"[::-1] for w, z in (FIELDS[4], FIELDS[0]))
    initial = unscan(HALF_LEAD, f"{seed:0{width}b}"[::-1])
    return prefix+unscan(Q*4, f"{6248:014b}"[::-1]+initial)


@dataclass(frozen=True)
class Report:
    tick: int
    released: int
    updated: int
    ready: int
    changed: bool


def replay(weights, value, width=16, seed=0, *, diagnostic=False, backend="auto"):
    """Measure complete moving windows on the finite blank-tail board."""
    weights = tuple(weights)
    board = launch(weights, payload(width, seed))
    row = board.row(value)
    start, ray = board.ticks+63, board.cut+90
    contacts = range(start, start+24*(sum(weights)//2+1), 24)
    dates = sorted({t+d for t in contacts for d in (0, 24, 26, 27)})
    windows = [(t, t-ray-width+1, width) for t in dates]
    engine, results = sample(row, windows, backend)
    count = sum(w*((value >> j) & 1) for j, w in enumerate(weights))
    k, b = divmod(count, 2)
    t = contacts[k]
    mask = (1 << width)-1
    word = seed
    samples = dict(zip(dates, (int(v, 2) for v in results)))
    for j in range(k):
        if samples[contacts[j]] != feed(word, FRONT[1]) & mask:
            raise AssertionError(("lost an earlier epoch", j))
        word = feed(word, HALF) & mask
    released = feed(word, FRONT[b]) & mask
    if samples[t] != released or released & 15 != CODE[8*b+k % 8]:
        raise AssertionError("wrong released value")

    def check(actual, c):
        updated = feed(released ^ (b ^ c), COMMAND[b]) & mask
        ready = feed(updated, "20") & mask
        if actual[t] != released or actual[t+24] != updated or actual[t+26] != ready:
            raise AssertionError("wrong register trajectory")
        if updated & 15 != CODE[8*c+UPDATE[b][c][k % 8]] or (ready >> 2) & 1 != 1-c:
            raise AssertionError("control or quotient was lost")
        changed = bool((actual[t+27] ^ ready) & 16)
        if changed != toggles(c, k):
            raise AssertionError("wrong physical write at the fifth cell")
        return Report(t, released, updated, ready, changed)

    natural = check(samples, b)
    if not diagnostic:
        return engine, natural
    _, edited = sample(row, windows, backend, flip=(t, t-ray))
    return engine, check(dict(zip(dates, (int(v, 2) for v in edited))), 1-b)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=int, nargs="+", default=[1, 2, 4, 8])
    parser.add_argument("--value", type=int, default=5)
    parser.add_argument("--width", type=int, default=16)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    verify()
    print(*replay(args.weights, args.value, args.width,
                  diagnostic=args.diagnostic, backend=args.backend))
