"""Raw Rule 30 replay with an indefinitely recurring 0001 writer."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.cycle.forward_loom_cycle import EVEN, alarm, decode, frames
from research.forward_loom.probe.forward_loom_probe import packed, step, weave
from research.forward_loom.seam.forward_loom_seam import source


def supply(n):
    """Western bits at distances 0 through n-1 from the detector."""
    if n < 0:
        raise ValueError("negative rail length")
    x, y = 179195, 0
    result = bytearray()
    for _ in range(n):
        result.append(x & 1)
        x, y = ((x >> 1) | ((x & 1) << 17)) ^ (x | y), x
    return bytes(result)


def script(bits):
    blocks = list(frames(bits))
    blocks[-1] = blocks[-1][:9] + EVEN[9:]
    return [(int(v), 0) for frame in blocks for b in frame for v in b+"1"]


def install(bits, size):
    return weave(script(bits), size, supply(size))


def cone(rail, ticks, upper=0, edit=None):
    if ticks < 0 or upper < 0 or len(rail) <= ticks:
        raise ValueError("invalid cone")
    x = packed(rail, 616 | (upper << 15), ticks)
    samples = []
    for t in range(ticks+1):
        if edit is not None and t == edit[0]:
            x ^= 1 << (ticks+edit[1])
        samples.append((x >> ticks) & 31)
        x = step(x)
    return samples


class Report(NamedTuple):
    command: int | None
    gap: int | None
    ordinary: int
    cycles: int
    edited_gap: int | None


def replay(bits, cycles=5, upper=0):
    if cycles < 0:
        raise ValueError("negative cycle count")
    start = 54*(len(bits)+1)
    ticks = start+18*cycles+4
    rail = install(bits, ticks+1)
    rows = cone(rail, ticks, upper)
    slots, mark, _ = source(bits, cycles=cycles)
    gap = alarm(rows)
    assert gap == (None if mark is None else 54*(len(slots)-1)+22)
    writes = 0
    for s in slots:
        assert decode(rows[54*s.i+22]) == (s.incoming, s.emitted)
        writes += int(s.emitted == "0001")
    if mark is not None or not cycles:
        return Report(mark, gap, writes, 0, None)
    for i in range(cycles):
        t = start + 18*i
        assert rows[t+12] >> 1 == 8
        assert rows[t+14] == 8
        assert rows[t+15] & 2 == 0
    t = start + 18*(cycles-1)
    for edit in ((t+12, 4), (t+14, 2)):
        altered = cone(rail, ticks, upper, edit)
        assert altered[:edit[0]] == rows[:edit[0]]
        assert altered[edit[0]] ^ rows[edit[0]] == 1 << edit[1]
        assert alarm(altered) == t+20
        assert altered[t+20] == 26
    return Report(None, None, writes, cycles, t+20)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0111")
    parser.add_argument("--cycles", type=int, default=5)
    options = parser.parse_args()
    print(replay(options.word, options.cycles))
