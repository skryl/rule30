"""Two endpoint marks, a three-cell Rule 30 patch and a one-cell veto.

The source audit follows actual cyclic-tag states to empty or repetition.
The receiver inspects site two on every tick, with no phase information.
A second twenty-cell gate allows whole-row counterfactual exchange.
"""
import argparse
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, PROGRAM, V, first_end, natural
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WEST = "".join(bit(61-j) for j in range(143))
EAST = "".join(bit(65+j) for j in range(143))
GATE_WEST = "".join(bit(52-j) for j in range(143))


def endpoints(m, a, b):
    """Two independent marks separated by m+1 ordinary blocks."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a binary pair")
    return "0111"+str(int(a))+"0111"+V*(natural(m)+1)+str(int(b))+"0111"


def taps(word):
    m = (len(binary(word))-19)//5
    if m < 0 or word != endpoints(m, int(word[4]), int(word[-5])):
        raise ValueError("not a two-endpoint queue")
    return m, int(word[4]), int(word[-5])


def source(word):
    """Return first empty command or None on a witnessed nonempty cycle."""
    m, _, _ = taps(word)
    seen = set()
    for t, state in enumerate(PROGRAM.states(word, 24*m+160)):
        if not state[1]:
            return t
        if state in seen:
            return None
        seen.add(state)
    raise AssertionError("no source witness within audit bound")


def install(word, k=0):
    """Place two complemented bits, choosing their order by length alone."""
    m, a, b = taps(word)
    cells = ["1", str(1-b), "1"]
    cells[0 if m % 5 < 2 else 2] = str(1-a)
    return Row("".join(cells), 24+286*natural(k), WEST, EAST)


def gate(word, n=0):
    """The separate exclusive-or gate with a blank eastern tail."""
    m, a, b = taps(word)
    if m % 5 >= 2:
        raise ValueError("the whole-row gate requires m = 0 or 1 modulo five")
    w = 0x902+8*(1-a)+128*b
    return Row(f"{w:020b}"[::-1], 15+13*natural(n), GATE_WEST, "0")


@dataclass(frozen=True)
class Reading:
    empty: int | None
    edits: tuple[tuple[int, int], ...]
    control: int
    first: int | None
    column: str


def replay(word, k=0, *, wait=0, toggle=False, whole=False, extra=250, backend="auto"):
    """Read one full site-two column, and inspect the earlier raw decision.

    When wait is positive the initial row has no input marks. Two or fewer
    interventions load the input after that many eleven-tick periods.
    The optional toggle changes one computed bit after it has been read.
    """
    if whole and wait:
        raise ValueError("the whole-row gate has no delayed loader")
    start = 11*natural(wait)
    writes = []
    if whole:
        row = gate(word, k)
        anchor = row.start-6
        control = 2
        expected = 39+26*k
    else:
        row = install(word, k)
        anchor = row.start-15
        control = start+15
        expected = start+50+572*k
        if wait:
            writes = [(start, row.start+j) for j, v in enumerate(row.data) if v == "0"]
            row = Row("111", row.start, WEST, EAST)
    if toggle:
        writes.append((control, anchor+11))
    through = expected+natural(extra)
    windows = [(t, 2, 1) for t in range(through+1)]
    windows.insert(control, (control, anchor+11, 1))
    if not whole:
        windows.insert(start+34, (start+33, anchor, 10))
    _, values = sample(row, windows, backend, flips=writes)
    if not whole:
        pulse = int(values.pop(start+34)[::-1], 2)
    decision = int(values.pop(control))
    column = "".join(values)
    first = first_end(column, "00")
    if first != first_break(column):
        raise AssertionError("the missing high and first double zero disagree")
    # Audit with the source only after physical sampling and detection.
    empty = source(word)
    if decision != int(empty is None):
        raise AssertionError("wrong raw decision")
    fired = (empty is not None) != bool(toggle)
    if first != (expected if fired else None):
        raise AssertionError((first, expected, fired))
    if not whole:
        if fired and pulse != 320:
            raise AssertionError("missing outgoing profile")
        before = expected if fired else len(column)
        if column[:before] != (BEAT*(1+before//11))[:before]:
            raise AssertionError("idle column changed")
    return Reading(empty, tuple(writes), decision, first, column)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("a", type=int, choices=(0, 1))
    p.add_argument("b", type=int, choices=(0, 1))
    p.add_argument("--k", type=int, default=0)
    p.add_argument("--wait", type=int, default=0)
    p.add_argument("--toggle", action="store_true")
    p.add_argument("--whole", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    w = endpoints(args.m, args.a, args.b)
    r = replay(w, args.k, wait=args.wait, toggle=args.toggle, whole=args.whole, backend=args.backend)
    print(f"queue {w}, first empty command {r.empty}, edits {r.edits}")
    print(f"raw decision {r.control}, first site-2 double zero {r.first}")


if __name__ == "__main__":
    main()
