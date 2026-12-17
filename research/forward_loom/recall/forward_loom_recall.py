"""Uninterrupted Seam writes followed by a stationary storage comparison.

The rail is compiled once for a pair of possible inputs. Its comparison
part is shared. Only a single raw temporal bit depends on the input.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.probe.forward_loom_probe import commands, packed, split, step, weave

TABLE = ("01", "11", "00", "0001")


def data(a, d, b):
    if min(a, d) < 0 or b not in (0, 1):
        raise ValueError("nonnegative lengths and a binary choice required")
    return "0"*(2*a+1) + str(int(b)) + "0"*(2*d+1)


def tag(a, d, b, extra_cycles=5):
    """An independent literal tag run. No sentinel is appended."""
    word = data(a, d, b)
    tape = "".join(s+"010" for s in word)
    end = 6*len(word) + 2*b
    for t in range(end + 4*extra_cycles*b):
        assert tape
        issue = TABLE[t % 4] if tape[0] == "1" else ""
        if t == 8*a+4:
            assert issue == "01"*b
        if t == 4*len(word)+4*a+3:
            assert issue == "0001"*b
        if t >= end and t % 4 == 3:
            assert issue == "0001"
        tape = tape[1:] + issue
    assert tape == "0001"*b
    return end


def script(word, k):
    if k < 0:
        raise ValueError("negative clearing interval")
    return [int(c) for b in word for c in "0111"+b+"111"+"0111"*3] + [1]*k


def stored(plan):
    """Compute a candidate for the common probe, independent of the choice."""
    x = 106
    for c in plan:
        assert c or not (x & 1)
        x = step(x) ^ c
    return x


class Pair(NamedTuple):
    reference: int
    alternative: int
    depth: int
    extra: int
    earliest: int
    west: bytes


def prepare(a, d, k):
    x, y = [stored(script(data(a, d, b), k)) for b in (1, 0)]
    s = split(x, y)
    if s is None:
        raise ValueError("pair is hidden")
    r, extra = s
    return Pair(x, y, r, extra,
                ((x ^ y) & -(x ^ y)).bit_length(), weave(commands(x, r, extra)))


def install(pair, bits, k):
    plan = script(bits, k)
    width = 4*len(plan)+len(pair.west)
    rail = weave([(c, 0) for c in plan], width+8, pair.west)
    assert rail[width:] == bytes([1, 0]*4)
    return rail[:width]


class Report(NamedTuple):
    empty_age: int
    active_age: int
    contact: int
    issue: int
    release: int
    first_site: int
    depth: int
    gap: int
    beat: int | None
    swaps: bool


def replay(a=5, d=25, k=208, tail=48):
    """Advance complete ordinary packed rows, including a pair of edited copies."""
    if tail < 1:
        raise ValueError("missing confirmation tick")
    pair = prepare(a, d, k)
    x, y, r, extra, pin, _ = pair
    release = 20*len(data(a, d, 0))+k
    contact = 40*a+24
    gap = release+2*r+extra
    n = gap+tail
    heartbeat = gap//2 if k % 2 == 0 and not extra else None
    bit = 1 << (pin-1)
    s = split(x, y ^ bit)
    swaps = (not extra and split(x, x ^ bit) == (r, 0)
             and (s is None or s[0] > r))
    rows = [packed(install(pair, data(a, d, b), k), 106, n) for b in (1, 0)]
    first = [None]*4
    prev = [1]*4
    for t in range(n+1):
        if t == contact:
            assert [(z >> n) & 7 for z in rows] == [5, 4]
        if t == contact+1:
            assert (rows[0] ^ rows[1]) >> t == 1 << (n+1-t)
        if t == contact+16:
            assert [(z >> n) & 15 for z in rows] == [8, 4]
        if t == release:
            assert [z >> (n+1) for z in rows] == [x, y]
            assert ((rows[0] ^ rows[1]) >> t) % (1 << (n+pin-t)) == 0
            if swaps:
                rows += [z ^ (1 << (n+pin)) for z in rows]
                prev[2:] = prev[:2]
        for i, z in enumerate(rows):
            now = (z >> n) & 1
            if heartbeat is not None and i < 2 and t % 2 and (not i or t < gap):
                assert now
            if not now and not prev[i] and first[i] is None:
                first[i] = t-1
            prev[i] = now
        rows = [step(z) for z in rows]
    assert first[:2] == [None, gap]
    if swaps:
        assert first[2:] == [gap, None]
    return Report(tag(a, d, 0), tag(a, d, 1), contact, contact+16,
                  release, pin, r, gap, heartbeat, swaps)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=int, default=5)
    parser.add_argument("--after", type=int, default=25)
    parser.add_argument("--clear", type=int, default=208)
    args = parser.parse_args()
    print(replay(args.before, args.after, args.clear))
