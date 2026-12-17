"""Read two generated Queue operands at the same stationary Rule 30 site.

Only the optional diagnostic edits use the computed command coordinates.
The ordinary observer synchronizes on 00 and uses the same two delays
for every input.
"""

from dataclasses import dataclass
from itertools import product

from research.compass_queue.flare_resend_train.compass_queue_flare_resend_train import tap
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.quick_stop.binary.quick_stop_binary import age
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "0"))
WEST = "".join(str(bit(46 - i)) for i in range(143))
DELAYS = (1298, 2774)
INPUTS = tuple(product(range(2), repeat=2))


def tape(a, b):
    if (a, b) not in INPUTS:
        raise ValueError("two binary operands required")
    return f"{int(a)}{1 - a}{int(b)}{1 - b}"


def board(a, b):
    """Pack four literal taps. There is no execution step in this encoder."""
    tape(a, b)
    w = 0x46EA27A8 ^ (a * 0xC000000) ^ (b * 0x1800000)
    return Row(f"{w:031b}"[::-1], 9, WEST)


def visits(a, b):
    """External source checks and the positions for the diagnostic edits."""
    row = board(a, b)
    fuel = int(row.data[::-1], 2)
    w = tape(a, b)
    slots = [9 + tap(fuel, j) for j in range(1, 7)]
    if slots[:4] != [36, 35, 33, 32] or "".join(str(row[j]) for j in slots[:4]) != w:
        raise AssertionError("literal input layout")
    if tuple(row[j] for j in (39, 40)) != (1, 0):
        raise AssertionError("program header")
    result = []
    for k, (_, letters) in enumerate(PROGRAM.states(w, 5)):
        t = age(k, letters) - age(0, w)
        result.append((t, t + slots[k], letters))
    if result[4][2] != w[::2] or result[5][2][0] != w[2]:
        raise AssertionError("generated tape")
    return result


def read(column):
    """One-column observer. The date of the first low is never supplied."""
    i = binary(column).find("00")
    if i < 0 or len(column) <= i + 1 + DELAYS[-1]:
        raise ValueError("insufficient column after synchronization")
    return tuple(int(column[i + 1 + d]) for d in DELAYS)


@dataclass(frozen=True)
class Movie:
    first: tuple[int, int]
    second: tuple[int, int]
    contacts: tuple[int, int]
    column: str


def _run(a, b, e, f, through, backend):
    """Execute one trajectory, including either, both or neither single-site edit."""
    if (e, f) not in INPUTS or through < 2802:
        raise ValueError("two binary edits and a horizon of at least 2802 required")
    first, second = [v[:2] for v in visits(a, b)[4:]]
    flips = [pin for pin, edit in zip((first, second), (e, f)) if edit]
    queries = [(t, 2, 1) for t in range(through + 1)]
    queries.extend([(t, j, 1) for t, j in (first, second)])
    queries.sort()
    _, data = sample(board(a, b), queries, backend, flips=flips)
    values = dict(zip(queries, data, strict=True))
    # sample reads each contact just before any edit on that tick.
    pair = tuple(int(values[t, j, 1]) for t, j in (first, second))
    column = "".join(values[t, 2, 1] for t in range(through + 1))
    if pair != (a, 1 - b) or column.find("00") != 27:
        raise AssertionError(("unexpected physical input", pair, column[:30]))
    return Movie(first, second, pair, column)


def replay(a, b, e=0, f=0, *, through=2802, backend="auto"):
    movie = _run(a, b, e, f, through, backend)
    if read(movie.column) != (a ^ e, b ^ f):
        raise AssertionError(("incorrect return", a, b, e, f))
    return movie


def search(through=2802, backend="auto"):
    """Replay the finite delay selection for the published patch.

    Look for a single tick implementing each truth table simultaneously
    on all four inputs and all four diagnostic choices.
    """
    cases = list(product(range(2), repeat=4))
    traces = [_run(*case, through, backend).column for case in cases]
    desired = ("".join(str(a ^ e) for a, b, e, f in cases),
               "".join(str(b ^ f) for a, b, e, f in cases))
    columns = ["".join(bits) for bits in zip(*traces)]
    return tuple([t - 28 for t in range(500, through + 1) if columns[t] == w] for w in desired)


if __name__ == "__main__":
    for a, b in INPUTS:
        m = replay(a, b)
        print(tape(a, b), m.first, m.second, m.contacts, read(m.column))
    print("common delays", search())
