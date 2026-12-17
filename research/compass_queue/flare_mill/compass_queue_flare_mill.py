"""A conditional 10, its later read, and an autonomous exhaustion alarm.

The orbit comes from a literal finite patch and two periodic tails. The
source run checks the signals after the physical simulation. No monitor
uses the underlying tag queue or its command clock to find an event.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("000", "0", "0111", "", "10"))
V = "00111"
LEFT = "".join(bit(46-i) for i in range(143))
BEAT = "01111011111"


def natural(i):
    if type(i) is not int or i < 0:
        raise ValueError("expected a natural number")
    return i


def tape(n, i=None):
    """n+1 circulating blocks with zero or one high operand."""
    if natural(n) < (0 if i is None else natural(i)):
        raise ValueError("select one of n+1 blocks")
    return "0111"+"".join("10111" if j == i else V for j in range(n+1))


def family(word):
    return (len(binary(word)) >= 9 and len(word) % 5 == 4
            and all(word[i:i+4] == "0111" for i in range(0, len(word), 5))
            and word[4::5].count("1") <= 1)


def station(n):
    return 3*natural(n)+7


def clock(p):
    return 2+286*natural(p)


def pin(p):
    return clock(p)+8


def point(p):
    return clock(p)+19


def stamp(j):
    return 572*(natural(j)//5)+(0, 8, 16, 24, 39)[j % 5]


def install(word):
    """Copy the original operands. Never search for the active one."""
    n = max(0, len(binary(word))-9)//5
    start = 9+286*station(n)
    hi = 123+286*(station(n)+n)
    data = [bit(38+j) for j in range(start, hi)]
    for i in range(n+1):
        pos = 4+5*i
        data[12+286*i] = word[pos] if pos < len(word) else "0"
    return Row("".join(data)+f"{176:08b}"[::-1], start, LEFT, "0")


def pending(n, j):
    if natural(j) > natural(n)+1:
        raise ValueError("outside the pending rotations")
    return "0111"+V*(n+1-j)+"10"+V*j


def first_end(bits, pattern):
    i = bits.find(pattern)
    return None if i < 0 else i+len(pattern)-1


@dataclass(frozen=True)
class Reading:
    p: int
    triple: int | None
    loss: int | None


@dataclass(frozen=True)
class Trace:
    readings: tuple[Reading, ...]
    column: str
    edits: tuple[tuple[int, int], ...]
    first_empty: int | None


def replay(word, *, wait=0, cancel=None, at_pin=False, through=None, backend="auto"):
    """With wait>0 launch one diagnostic edit on the continuing row.

    Optional cancel=j deletes the pending word's presence bit on the
    comparison copy. at_pin uses the last bit of that station's first
    000 instead. Only the downstream clocks are certified after veto.
    """
    if not family(word):
        raise ValueError("expected 0111 and n+1 blocks with at most one high")
    n = (len(word)-9)//5
    start = station(n)
    heads = word[4::5]
    i = heads.find("1")
    if i < 0 and (wait or cancel is not None):
        raise ValueError("no operand selected")
    if at_pin and cancel is None:
        raise ValueError("select a pending word to veto")
    edits = []
    if natural(wait):
        edits.append((572*wait, point(start+i)))
    cut = None
    if cancel is not None:
        if natural(cancel) > n+1:
            raise ValueError("outside the pending rotations")
        cut = start-cancel-1
        edits.append((572*(wait+i+1+cancel)+(24 if at_pin else 0),
                      pin(cut) if at_pin else point(cut)))
    # Common observation horizon for all assignments of this width.
    last = 572*(wait+start+n)+39
    if through is None:
        through = last+80
    if natural(through) < last:
        raise ValueError("scan must cover all candidates at this width")
    x = install(tape(n) if wait else word)
    probes = [start-j for j in range(n+3)]+[0]
    windows = ((t, clock(p), 20) for t in range(through+1) for p in probes)
    _, rows = sample(x, windows, backend, flips=edits)
    # The sampler returns the unmodified strip at each edit tick.
    # Include the edited bit itself in the observed row at that tick.
    for tick, site in edits:
        for a, p in enumerate(probes):
            j = site-clock(p)
            if 0 <= j < 20:
                m = tick*len(probes)+a
                rows[m] = rows[m][:j]+str(1-int(rows[m][j]))+rows[m][j+1:]

    readings = []
    for a, p in enumerate(probes):
        strip = rows[a::len(probes)]
        column = "".join(z[0] for z in strip)
        sensor = "".join(z[8] for z in strip)
        loss = first_end(column, "00")
        if first_break(column) != loss:
            raise AssertionError("column detectors disagree")
        stop = first_end(sensor, "000")
        readings.append(Reading(p, stop, loss))
        if i < 0 or (cut is not None and p <= cut):
            if column != (BEAT*((through+11)//11))[:through+1]:
                raise AssertionError("clock changed on a protected copy")
            if i < 0 and stop is not None:
                raise AssertionError("spurious continuing signal")
            continue
        t = 572*(wait+start+i-p)
        if (stop, loss) != (t+24, t+39):
            raise AssertionError((p, stop, loss, t))
        if any(strip[z][19] != "0" for z in range(0, t, 572)) or strip[t][19] != "1":
            raise AssertionError("presence bit failed to move one slot per rotation")

    # Source audit, independent of event detection and row construction.
    def prefix(t, a):
        z = rows[t*len(probes)+a]
        return z[9:13]+z[19]

    empty = None
    if i >= 0:
        steps = 5*(start+i)+4
        qs = [q for _, q in PROGRAM.states(word, steps)]
        if len(qs) != steps+1 or qs[-2:] != ["0", ""]:
            raise AssertionError("wrong terminal singleton")
        for j in range(i+1):
            if prefix(572*(wait+j), 0) != qs[5*j][:5]:
                raise AssertionError("input receiver mismatch")
        for j in range(n+2):
            k = i+1+j
            if qs[5*k] != pending(n, j):
                raise AssertionError("wrong generated pair")
            if (cancel is None or j < cancel) and prefix(572*(wait+k), n+2) != qs[5*k][:5]:
                raise AssertionError("generated receiver mismatch")
        if cancel is None:
            empty = 5*wait+steps
            if readings[-1].loss != stamp(empty):
                raise AssertionError("wrong command time")
        else:
            q = qs[5*(i+1+cancel)]
            pos = 4+5*(n+1-cancel)
            if q[pos:pos+2] != "10" or q[:pos]+q[pos+2:] != tape(n):
                raise AssertionError("packet erasure failed")
    return Trace(tuple(readings), column, tuple(edits), empty)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("i", type=int, nargs="?", help="editable block index, 0 to n")
    p.add_argument("--wait", type=int, default=0)
    p.add_argument("--cancel", type=int)
    p.add_argument("--at-pin", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    w = tape(args.n, args.i)
    y = replay(w, wait=args.wait, cancel=args.cancel, at_pin=args.at_pin, backend=args.backend)
    print(f"input {w}, edits {y.edits}, first empty command {y.first_empty}")
    for r in y.readings:
        print(f"site {pin(r.p)} first 000 at {r.triple}, site {clock(r.p)} first 00 at {r.loss}")


if __name__ == "__main__":
    main()
