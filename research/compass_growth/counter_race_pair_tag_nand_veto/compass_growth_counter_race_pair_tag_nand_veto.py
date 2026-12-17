"""Stationary logic and one-cell interventions on a returning cyclic tag pair.

An unedited run uses the same constructor and source as PairTag Nand.
A veto or drop flips one cell in a separate exact Rule 30 cone. The
checker compares complete command tapes only after the raw run ends.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_nand.compass_growth_counter_race_pair_tag_nand import (
    PAIRS, PROGRAM, Trace, changed, encode, first_suffix, observe, tape,
)
from research.general.orbits.orbits import sample


# Tick relative to the first suffix command, physical site
PINS = {
    "input": (1, 10),
    "nand": (2, 9),
    "and": (3, 10),
    "returnNand": (9, 8),
    "returnAnd": (10, 9),
}


class Trial(NamedTuple):
    trace: Trace
    edits: tuple
    through: int
    empty: int | None


def windows(row, start, stop, left, width, backend="auto", edits=()):
    """Report inclusive ticks, showing the changed cell on its edit tick."""
    _, data = sample(row, ((i, left, width) for i in range(start, stop+1)),
                     backend, flips=edits)
    for when, site in edits:
        if start <= when <= stop and left <= site < left+width:
            data[when-start] = changed(data[when-start], site-left)
    return data


def pins(n, pair, backend="auto", *, replace=None):
    """Raw sites 8 through 11. Optionally replace the two complemented pins."""
    z, t = encode(tape(n, pair)), first_suffix(n)
    if replace is not None and replace not in PAIRS:
        raise ValueError("supply a binary pair")
    target = pair if replace is None else replace
    edits = tuple((t+1, 9+i) for i in range(2) if target[i] != pair[i])
    data = windows(z, t, t+10, 8, 4, backend, edits)
    x, y = map(int, target)
    nand = str(1-x*y)
    if data[1][:3] != f"0{1-x}{1-y}" or data[2][:2] != str(x)+nand:
        raise AssertionError(("substitution", pair, target, data))
    if replace is None:
        if (data[0][0]+data[0][3] != pair or data[2][2:] != str(x)+"1" or
                data[3][2:] != f"{x*y}{1-x}" or data[5][0]+data[5][3] != 2*nand or
                data[9][0] != nand):
            raise AssertionError(("unedited", pair, data))
    return data


def station(row, through, backend="auto", edits=()):
    """Add one simultaneous word to the earlier eight-site alarm."""
    trace = observe(row, through, backend, edits)
    stop = through if trace.first is None else trace.first
    data = windows(row, 0, stop, 7, 5, backend, edits)
    first = next((i for i, bits in enumerate(data) if bits == "10011"), trace.first)
    return trace._replace(first=first)


def check(word, t, trace, pin, drop_tick):
    """Check command tapes and the explicitly changed items at the receiver."""
    q = word
    for i, read in enumerate(trace.reads):
        phase = i % 3
        if pin is not None:
            # After a change between commands, compare with the tape
            # visible on the first subsequent command.
            if pin == "input" and read.tick == t+1:
                q = "10"
            elif pin == "nand" and read.tick == t+2:
                q = "011"
            elif PINS[pin][0] > 2 and read.tick == t+11:
                q = "11" if word[-2:] == "10" else ""
        if read.tick == drop_tick:
            if q != "11":
                raise AssertionError(("missing generated pair", read, q))
            q = "01"
        if read.phase != phase or (read.tick >= t and read.decoded != q):
            raise AssertionError(("active tape", read, q))
        if not q:
            return read.tick
        if read.head != q[0]:
            raise AssertionError(("head", read, q))
        q = q[1:]+(PROGRAM.rules[phase] if q[0] == "1" else "")
    return None


def replay(n, pair, laps=4, backend="auto", *, pin=None, drop=None):
    """Run through at least laps returns, plus the last edit's report window."""
    word, t = tape(n, pair), first_suffix(n)
    if laps < 1:
        raise ValueError("choose at least one lap")
    edits = []
    if pin is not None:
        if pin not in PINS or (pair != "10" and (pair != "11" or pin != "returnNand")):
            raise ValueError("use any veto on 10, or returnNand on 11")
        offset, site = PINS[pin]
        edits.append((t+offset, site))
    live = (pair == "10" and pin is not None) or (pair == "11" and pin is None)
    u = None
    if drop is not None:
        if drop < 0 or not live:
            raise ValueError("choose a nonnegative generated-pair index on a live branch")
        u = t+11+11*drop
        edits.append((u, 8))
    edits = tuple(edits)
    through = max(t+11*laps, u or 0)+32
    trace = station(encode(word), through, backend, edits)
    empty = check(word, t, trace, pin, u)
    if u is not None:
        expected = u+13, u+13, u+17
    elif live:
        expected = None, None, None
    elif pair[0] == "1":
        expected = t+11, t+24, t+28
    else:
        expected = t+(2 if pair == "00" else 13), t+13, t+17
    if trace[2:] != expected or empty != trace.first:
        raise AssertionError(("station", trace[2:], expected, empty))
    return Trial(trace, edits, through, empty)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("pair", choices=PAIRS)
    cli.add_argument("--laps", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--pin", choices=PINS)
    cli.add_argument("--drop", type=int)
    args = cli.parse_args()
    t = first_suffix(args.n)
    trial = replay(args.n, args.pair, args.laps, args.backend, pin=args.pin, drop=args.drop)
    print("edits", trial.edits, "through", trial.through)
    raw = windows(encode(tape(args.n, args.pair)), t, t+11, 8, 4, args.backend, trial.edits)
    for i, line in enumerate(raw):
        print("tick", t+i, "8..11", line)
    for r in trial.trace.reads:
        if r.tick >= t and (r.tick <= t+13 or (trial.empty and r.tick >= trial.empty-13)):
            print("tick", r.tick, "phase", r.phase, "tape", r.decoded or "empty")
        if r.tick == trial.empty:
            break
    print("empty", trial.empty, "alarm", trial.trace.first,
          "site 4 triple", trial.trace.column, "0011", trial.trace.spatial)
