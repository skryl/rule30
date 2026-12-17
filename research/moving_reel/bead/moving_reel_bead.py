"""Bobbin toggles one real high position, writes 3 or 4 and reads the result."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race_select.compass_growth_counter_race_select import clock, closing, deadline, encode, wire
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags, tree
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.general.orbits.orbits import first, sample


def nest(w, n):
    if n < 0:
        raise ValueError("negative depth")
    for _ in range(n):
        w = w.replace("3", "333033")
    return w


def ahead(i, j):
    return tree(i + 1) + nest("33300003333", j)


def records(i, j, b):
    if min(i, j) < 0 or b not in (0, 1):
        raise ValueError("expected two nonnegative depths and one bit")
    return tags(ahead(i, j)) + ("100000", "000010")[b] + tags(nest("333", j)) + "0000"


@dataclass(frozen=True)
class Command:
    tick: int
    residue: int
    write: int
    appended: tuple


def pop(t, word, index):
    """Follow the append cursor up to the requested actual high command."""
    pos = t + len(word)
    for k, bit in enumerate(word):
        if bit == "0":
            continue
        r = (t+k) % 5
        if index == 0:
            new = tuple((pos+u) % 5 for u, v in enumerate(TABLE[r]) if v == "1")
            return Command(t+k, r, pos % 5, new)
        pos += len(TABLE[r])
        index -= 1
    raise AssertionError("high position missing")


def trace(i, j, b):
    """Replay ordinary source generations through blank or a live invariant."""
    taps = []
    reread = None
    u = load(records(i, j, b))
    for gen, (t, w, state) in enumerate(literal(u, min(i, j)+10)):
        if not w:
            return taps, reread, t
        n = gen - 2
        if 0 <= n <= min(i, j):
            c = pop(t, w, len(ahead(i-n, j-n)))
            if c.residue not in (1, 2) or c.write != (2 if n == j else 0):
                raise AssertionError("wrong phase")
            if taps and taps[-1].appended != (c.residue,):
                raise AssertionError("previous appendant was lost")
            taps.append(c)
        if n == j+1 and j <= i:
            reread = pop(t, w, len(state.ones)-1)
            if taps[-1].appended != (reread.residue,):
                raise AssertionError("wrong terminal digit")
        if state.ones and ((state.write == 4 and 3 not in state.ones) or
                           (state.write == 0 and set(state.ones) == {0})):
            return taps, reread, None
    raise AssertionError("no terminal certificate")


@dataclass(frozen=True)
class Trial:
    backend: str
    taps: tuple
    reread: Command | None
    empty: int | None
    alarm: int | None
    through: int
    edits: int


def replay(i, j, b, backend="auto", *, exhaustive=False):
    taps, reread, empty = trace(i, j, b)
    x, y = i+1, j+1
    # Crop only to the union of the required cones. On a guaranteed early
    # western veto include the shield transition and 12 more ticks.
    stop = deadline(y)
    through = min(stop+12, closing(x)+12)
    z = encode(x, y, 1-b, lo=-through-2)
    windows = []
    for n in range(len(taps)):
        t, p = clock(n), wire(y, n)
        windows.append((t, p-2, 3))
        windows.extend((t+d, p-d, 1) for d in range(1, 27))
    windows.sort()
    seen = dict(zip(windows, sample(z, windows, backend)[1]))
    for n, c in enumerate(taps):
        t, p = clock(n), wire(y, n)
        if seen[t, p-2, 3] != "10" + str(c.residue-1):
            raise AssertionError("selector command")
        base = 3 if n == j else 1
        if any(int(seen[t+d, p-d, 1])+base != c.appended[0] for d in range(1, 27)):
            raise AssertionError("physical write or carry")
    if reread and 3+int(seen[clock(y), wire(y, y), 1]) != reread.residue:
        raise AssertionError("terminal reread")
    name, alarm = first(z, "0011", through, backend, site=-2)
    if alarm != (None if empty is None else stop):
        raise AssertionError("source and alarm disagree")
    edits = 0
    if j <= i:
        for n in range(j+1):
            for d in (range(1, 27) if exhaustive else (1, 13, 26)):
                hit = first(z, "0011", through, backend, site=-2,
                            flip=(clock(n)+d, wire(y, n)-d))[1]
                if hit != (stop if alarm is None else None):
                    raise AssertionError("one-site diagnostic")
                edits += 1
    return Trial(name, tuple(taps), reread, empty, alarm, through, edits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("i", type=int)
    parser.add_argument("j", type=int)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    print(replay(args.i, args.j, args.b, args.backend, exhaustive=args.exhaustive))
