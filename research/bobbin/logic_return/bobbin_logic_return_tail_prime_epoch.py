"""A moving two-cell register driven by a physical weighted pulse count.

All possible release windows are sampled on one ordinary orbit. The count
is used after simulation to check the measured contacts, never to prepare
the row or to control the simulation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import (
    PATTERNS, Q, _feed, _piece,
)
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup.weighted import launch
from research.general.orbits.orbits import sample

HALF = "200202000202120121212220"
QUARTER = "200212200020201220121202001212120121212020021221"
HALF_LEAD = "1212220"
QUARTER_LEAD = "12020021221"
HALF_END = ("20020201222", "20020200020212012122")
QUARTER_END = (
    "200202012220200",
    "200212200020202001212020020",
    "200212200020201220121202002120121212120",
    "200212200020201220121202001212120121212121212121212",
)


def verify():
    """Check the exact steady and finite open-end certificates."""
    for width, word, unit, lead, ends, marker in (
            (14, 6248, HALF, HALF_LEAD, HALF_END, HALF_END[0]),
            (10, 272, QUARTER, QUARTER_LEAD, QUARTER_END, PATTERNS[0])):
        out, after = _feed(width, word, map(int, Q*len(ends)))
        if after != word or "".join(map(str, out))+lead != lead+unit:
            raise AssertionError("clock or field did not return")
        for b, end in enumerate(ends):
            src = tuple(map(int, Q*b+marker))
            actual = "".join(map(str, _piece(width, word, src)))
            if not actual.startswith(lead+end):
                raise AssertionError((b, actual, lead+end))
            if any(x.startswith(end) or end.startswith(x)
                   for x in (unit, *ends[:b])):
                raise AssertionError("ambiguous release")


def payload(seed, suffix=""):
    """Prepare only a fixed initial value and arbitrary subsequent cells."""
    if seed not in range(4) or set(suffix) - {"0", "1"}:
        raise ValueError("expected a two-bit seed and a binary suffix")
    return f"{6248:014b}"[::-1]+unscan(HALF_LEAD, f"{seed:02b}"[::-1]+suffix)


@dataclass(frozen=True)
class Event:
    time: int
    stored: int
    gate: int
    result: int


def replay(weights, value, seed=0, suffix="", *, backend="auto"):
    """Check every complete epoch and the live gate on the release epoch."""
    board = launch(tuple(weights), payload(seed, suffix))
    times = range(board.ticks+7, board.ticks+8+24*(sum(board.weights)//2), 24)
    windows = [(t+d, t+d-board.cut-15, 2) for t in times for d in (0, 9, 11)]
    if suffix:
        windows.insert(0, (times[0], times[0]-board.cut-15-len(suffix), len(suffix)))
    engine, values = sample(board.row(value), windows, backend)
    if suffix and values.pop(0)[::-1] != suffix:
        raise AssertionError("lost independent payload")
    count = sum(w*((value >> j) & 1) for j, w in enumerate(board.weights))
    k, b = divmod(count, 2)
    for j in range(k+1):
        if int(values[3*j], 2) != (seed+j) % 4:
            raise AssertionError(("counter", seed, j, values[3*j]))
    event = Event(times[k], *(int(v, 2) for v in values[3*k:3*k+3]))
    z = event.stored
    expected_gate = (z ^ 1) ^ (2 if z & 1 and not b else 0)
    expected_result = (2-z if b else z+1) % 4
    if event.gate != expected_gate or event.result != expected_result:
        raise AssertionError((event, expected_gate, expected_result))
    return engine, event


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--weights", type=int, nargs="+", default=[1, 2, 4, 8])
    parser.add_argument("--value", type=int, default=13)
    args = parser.parse_args()
    verify()
    print(*replay(args.weights, args.value, args.seed))
