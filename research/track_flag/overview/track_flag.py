"""A stationary first-high receiver on the full Twin.Fixed common input cone.

This checks the finite observations used by TrackFlagPulse and TrackFlagGuard.
The unbounded eight-command simulation and monitor are proved separately in Lean.
"""
from argparse import ArgumentParser
from functools import cache

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import (
    LABELS, MARK, OPEN, PERIOD, PHASES, SLOT, WIDTHS, issue, word,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
from research.track_chime.beat.track_chime_beat import _wait

FIRST, LAST = 13243, 2111083
PICK = PERIOD + 7
INVERSE = (7, 13, 2, 1, 0, 10, 14, 4, 8, 6, 11, 5, 12, 3, 9, 15)


def enabled(q, m):
    """Only the final slot of a period admits a high."""
    if q < 0 or m < 0:
        raise ValueError("nonnegative periods and slots required")
    return m % (2*q+1) == 2*q


def advance(state, high, listen):
    """Bit zero toggles every turn. Bit one remembers any admitted high."""
    return (state ^ 1) | (2 if high and listen else 0)


def chart(listen):
    """All sixteen bridge entries, including unused labels."""
    updates = {5: 2}
    for state, i in enumerate(LABELS[:3]):
        for high, j in enumerate(OPEN[i]):
            updates[j] = advance(state, high, listen)
    return tuple(INVERSE[LABELS[updates.get(i, 3)]] for i in range(16))


@cache
def common():
    """The common emitted X words in TrackFlagPrefix."""
    return "10000000"*86 + "01000000" + "10000000"*262143


def header(bit):
    """Diagonal.station installed at label 5 and initialized at site 34."""
    return word(PHASES[5], 28) + word(36, 6) + str(int(bit)) + word(496, 13208)


def prepend(listen, future, backend):
    x = future
    for _ in range(4):
        x = _wait(1240, x, backend)
    x = board(bridge(chart(listen)), 0, x, backend=backend).data[:-WIDTHS[0]]
    x = issue(x, backend)
    if len(x) != SLOT+len(future):
        raise AssertionError("incorrect western program length")
    return x


@cache
def west(q, last, backend):
    """Through a pickup only the last slot's gate prefix is needed."""
    x = issue(backend=backend)
    for i in reversed(range(last)):
        x = prepend(enabled(q, i), x, backend)
    return x


def replay(q, bit, last, backend="auto"):
    """Sample one rectangular light cone, including the physical returns."""
    if not 0 <= last <= 2:
        raise ValueError("the common literal prefix covers the first three pickups")
    prefix = west(q, last, backend)
    x = Row(prefix + header(bit) + common() + "1", -len(prefix))
    windows = []
    for i in range(last+1):
        windows.extend([(i*SLOT, 0, 33), (i*SLOT+PICK, 17, 1)])
    if min(x-t for t, x, _ in windows) < -len(prefix):
        raise AssertionError("western control too short")
    if max(x+t+w for t, x, w in windows) > LAST:
        raise AssertionError("measurement exceeds common prefix")
    engine, values = sample(x, windows, backend)
    state = 0
    for i in range(last+1):
        cells, raw = values[2*i:2*i+2]
        label = LABELS[state]
        if not cells.startswith(word(PHASES[label], WIDTHS[label])):
            raise AssertionError(("incorrect physical return", i, state, cells))
        if int(cells[18]) != i % 2 or int(cells[11]) != int(state >= 2):
            raise AssertionError(("heartbeat or memory", i, cells))
        state = advance(state, int(raw), enabled(q, i))
    return engine, "".join(values[1::2]), state


def first_possible(q, raw):
    """Earliest monitor start implied by these samples, or a lower bound."""
    i = next((i for i, b in enumerate(raw) if b == "1" and enabled(q, i)), None)
    known = i is not None
    if not known:
        i = len(raw)
        i += (2*q-i) % (2*q+1)
    return known, SLOT*(i+1+i%2) + MARK


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true", help="include the million-tick cones")
    args = cli.parse_args()
    for q, bit in ((0, False), (0, True), (1, False), (1, True)):
        last = (2 if q else int(not bit)) if args.full else 0
        engine, raw, state = replay(q, bit, last, args.backend)
        exact, tick = first_possible(q, raw)
        print(f"{engine} period={2*q+1} input34={int(bit)} pickups={raw} "
              f"next={state} alarm{'=' if exact else '>='}{tick}", flush=True)


if __name__ == "__main__":
    main()
