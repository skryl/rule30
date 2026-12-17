#!/usr/bin/env python3
"""Moving command recurrence and local physical replay of its two outcomes."""

from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _back, _bits
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.probe.double_tape_probe import CARD
from research.double_tape.probe_distance.double_tape_probe_distance import GAP, STEP, _header, _reading, _windows_at, countdown
from research.double_tape.probe_machine.double_tape_probe_machine import Pair, Turn
from research.double_tape.three.double_tape_three import EDGE, PERIOD
from research.double_tape.three_cycle.double_tape_three_cycle import _read, _windows, _write, tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def restored(lower, p, n, backend="auto"):
    """Replay every visit for a small lower word. Cost grows exponentially."""
    width = len(binary(lower))
    _natural(n)
    x = countdown(p, n << width)
    row = Row(lower+x.data, -2-width, right=x.right)
    windows = []
    for i in range(n+1):
        t = STEP*(i << width)
        if width:
            windows.append((t, t-2-width, width))
        windows.extend(_windows_at(i << width, 0))
    words = iter(sample(row, windows, backend)[1])
    visits = []
    for _ in range(n+1):
        if width and next(words) != lower:
            raise AssertionError("the moving command did not recover")
        visits.append(_reading(words))
    return tuple(visits)


def width(pair):
    return PERIOD+pair.period


def marker(pair, n):
    """Sparse marker location. There is no need to allocate the entire gap."""
    _natural(n)
    return 14+GAP*(n << width(pair))


@lru_cache(maxsize=8)
def script(pair, backend="auto"):
    lower = _back(tape(pair.commands, backend), PERIOD, EDGE, backend)+CARD
    if len(lower) != width(pair):
        raise AssertionError("incorrect command size")
    return lower


def local(pair, p, n, backend="auto"):
    """Replay one complete visit with remaining amount n.

    For a positive amount the marker lies beyond the sampled cone.
    This does not simulate the astronomical gap between full debits.
    """
    commands = pair.commands
    windows = _windows_at(0, 0)
    windows += [(PERIOD+t, j, w) for t, j, w in _windows(commands, None)[0]]
    bound = max(t+j+w for t, j, w in windows)
    position = marker(pair, n)
    if n and position < bound:
        raise AssertionError("a positive marker entered the replay cone")
    if n:
        top = Row(_bits(_header(p), 13), -2, right=_stock(-5, 101))
    else:
        top = countdown(p, 0)
    row = Row(script(pair, backend)+top.data, -2-width(pair), right=top.right)
    words = iter(sample(row, windows, backend)[1])
    bit = _reading(words)[2]
    state, _ = _read(words)
    if bit != p ^ (n == 0) or state != 1+bit:
        raise AssertionError("the marker sample did not reach the arithmetic")
    writes = []
    for cmd in commands:
        w = _write(words, cmd, state, False)
        state, _ = _read(words)
        if state != cmd.dispatch[w.packet]:
            raise AssertionError("incorrect packet dispatch")
        writes.append(w)
    a, b = writes
    if a.trigger != bit or b.trigger != a.raw & 1 or state != 1-(b.raw & 1):
        raise AssertionError("incorrect physical borrow path")
    return Turn(width(pair), (bit,), a, b)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("p", type=int, choices=(0, 1))
    parser.add_argument("--word", help="also replay recurrence for a short lower word")
    args = parser.parse_args()
    pair = Pair(args.x, args.y)
    print("ticks between visits", f"{STEP} * 2^{width(pair)}")
    for n in (1, 0):
        print("local visit with remaining amount", n, local(pair, args.p, n))
    if args.word is not None:
        print("short-word direct replay", restored(args.word, args.p, 1))


if __name__ == "__main__":
    main()
