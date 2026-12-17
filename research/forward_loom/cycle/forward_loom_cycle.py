"""An 18-step physical return and a 54-step cyclic tag command.

The western row depends on the input word alone.  The comparison
against a tag run occurs after the cellular automaton has advanced.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.probe.forward_loom_probe import packed, step, weave
from research.forward_loom.seam.forward_loom_seam import source


HOLD = "101110100"
EVEN = "101110100010110100101110100"
ODD = "101110101010111111101110100"


def frames(bits):
    if set(bits) - set("01"):
        raise ValueError("expected a binary word")
    for i, c in enumerate(bits + "1"):
        yield HOLD*3 if c == "0" else ODD if i % 2 else EVEN


def commands(bits):
    return [(int(v), 0) for frame in frames(bits) for b in frame for v in b+"1"]


def install(bits, size=None):
    return weave(commands(bits), size)


def rows(bits, extra=18, upper=0, reverse=None):
    """Raw shrinking cone. The low bit of each result is site zero.

    At an optional raw frame index reverse only site two during
    tick eighteen, preserving the entire remainder of the row.
    """
    if min(upper, extra) < 0:
        raise ValueError("negative suffix or replay duration")
    if reverse is not None and not 0 <= reverse <= len(bits):
        raise ValueError("invalid frame index")
    ticks = 54*(len(bits)+1)+extra
    x = packed(install(bits, ticks+1), 616 | (upper << 15), ticks)
    samples = []
    for t in range(ticks+1):
        if reverse is not None and t == 54*reverse+18:
            x ^= 4 << ticks
        samples.append((x >> ticks) & 0xFFFF)
        x = step(x)
    return samples


def decode(x):
    if x & 1:
        return "", ""
    bit = lambda j: str((x >> j) & 1)
    return bit(2)+bit(3), "".join(bit(j) for j in ((3, 4) if x & 2 else range(4)))


def alarm(samples):
    gap = next((i for i, (x, y) in enumerate(zip(samples, samples[1:]))
                if not (x | y) & 1), None)
    miss = next((i for i in range(1, len(samples), 2) if not samples[i] & 1), None)
    spatial = next((i for i, x in enumerate(samples) if x & 3 == 2), None)
    assert gap == spatial and miss == (None if gap is None else gap+1)
    return gap


class Report(NamedTuple):
    writes: int
    vacant: int
    mark: int | None
    first_gap: int | None


def replay(bits, upper=0, extra=18):
    r = rows(bits, extra, upper)
    gap = alarm(r)
    slots, mark, _ = source(bits, cycles=3)
    assert gap == (None if mark is None else 54*(len(slots)-1)+22)
    writes = vacant = 0
    for slot in slots:
        t = 54*slot.i
        p = writes % 2
        for d, east in ((0, 8+2*p), (10, 2+8*(1-p)), (12, 8*(1-p)), (14, 4+10*p)):
            assert (r[t+d] >> 1) & 15 == east
        assert (r[t+15] >> 1) & 1 == p
        assert (r[t+18] >> 2) & 1 == (slot.phase//2 if slot.incoming else p)
        assert decode(r[t+22]) == (slot.incoming, slot.emitted)
        if slot.emitted == "11":
            assert r[t+22] & 31 == 26
            break
        writes += int(slot.emitted == "0001")
        vacant += int(not slot.emitted)
        assert (r[t+54] >> 2) & 1 == writes % 2
    if gap is None:
        assert all(v & 1 for v in r[54*(len(bits)+1):])
    return Report(writes, vacant, mark, gap)


def pair(k, n, upper=0):
    if min(k, n) < 0:
        raise ValueError("negative counts")
    early, late = "0"+"1"*k, "1"*(n+1)
    cases = (early+"0"+late, early+"1"+late)
    t = 54*(k+2)+18
    positive, negative = (replay(w, upper) for w in cases)
    assert positive == Report(k, 2, 8*k+4*n+21, t+4)
    assert negative == Report(k+n+3, 1, None, None)
    for w, expected in zip(cases, (None, t+4)):
        a = rows(w, upper=upper)
        b = rows(w, upper=upper, reverse=k+2)
        assert a[:t] == b[:t] and a[t] ^ b[t] == 4
        assert alarm(b) == expected
        assert decode(b[t+4]) == ("01", "0001" if expected is None else "11")
    return positive, negative


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="011011")
    parser.add_argument("--upper", type=int, default=0)
    parsed = parser.parse_args()
    print(replay(parsed.word, parsed.upper))
