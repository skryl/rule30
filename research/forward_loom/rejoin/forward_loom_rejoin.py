"""An active storage return feeding another stationary Seam writer.

The only inputs to the installer are the first free bit b and the
unrestricted continuation. The two comparison masks are constants.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.probe.forward_loom_probe import packed, step, weave
from research.forward_loom.recall.forward_loom_recall import data, script
from research.forward_loom.seam.forward_loom_seam import commands, source
from research.watch.program.watch_program import WALL, plan

MASK = 0x1530F363DDC19955FA15A2E182059C6BD9F8A
SIDE = 0x114F10000204030008002081123820038040
STORE = 1468
START = 1758


def lead(b):
    return data(5, 25, b)


def controls(b, w):
    seq = [(c, 0) for c in script(lead(b), 208)]
    for i in range(145):
        seq += [((MASK >> i) & 1, (SIDE >> i) & 1), (1, 0)]
    seq += [(c, 0) for c in plan(commands(w))]
    return seq


def install(b, w, size=None):
    """Western sites 0, -1, ... . The full patch is used when size is omitted."""
    seq = controls(b, w)
    if size is None:
        size = 31*(len(seq)//2)
    tail = WALL*((size+154)//155)
    return weave(seq, size, tail)


class Result(NamedTuple):
    command: int | None
    gap: int | None
    writes: int
    phase_word: int


def inspect(col, b, w):
    slots, mark, _ = source(lead(b)+w)
    miss = next((i for i in range(1, len(col), 2) if not col[i] & 1), None)
    gap = next((t for t in range(len(col)-1) if not (col[t] | col[t+1]) & 1), None)
    expected = None if mark is None else START+20*(len(slots)-63)
    assert gap == expected
    assert miss == (None if gap is None else gap+1)
    word = (col[START] >> 1) & 8191
    assert word == (3690 if b else 1188)
    items = slots[63:]
    for i, s in enumerate(items):
        t = START+20*i
        assert col[t+4] & 7 == 4*(s.phase//2)+bool(s.incoming)
        assert (col[t+5] >> 1) & 1 == ((s.phase//2) ^ bool(s.incoming))
        if s.emitted == "11":
            assert t+20 == gap and (col[t+20] >> 3) & 3 == 3
        elif s.emitted == "0001":
            assert col[t+20] & 15 == 8
        else:
            assert not s.incoming
            assert col[t+20] & 7 == 4*(s.phase//2)
    writes = sum(s.emitted == "0001" for s in items)
    return Result(mark, gap, writes, word)


def replay(w="", tail=32):
    """Run both ordinary rows and both storage-cell interventions."""
    if tail < 1:
        raise ValueError("at least one tick after the last possible gap")
    n = START + 20*(len(w)+1) + tail
    rows = [packed(install(b, w, n+1), 106, n) for b in (0, 1)]
    cols = [[] for _ in range(4)]
    for t in range(n+1):
        if t == 225:
            assert (rows[0] ^ rows[1]) >> t == 1 << (n+1-t)
        if t == 240:
            assert [(z >> n) & 15 for z in rows] == [4, 8]
        if t == STORE:
            assert ((rows[0] ^ rows[1]) >> t) % (1 << (n+86-t)) == 1 << (n+85-t)
            rows.extend([z ^ (1 << (n+85)) for z in rows])
            cols[2:] = [c.copy() for c in cols[:2]]
        for j, z in enumerate(rows):
            cols[j].append((z >> n) & 16383)
        rows = [step(z) for z in rows]
    results = [inspect(col, b, w) for col, b in zip(cols, (0, 1, 1, 0))]
    assert results[:2] == results[3:1:-1]
    return tuple(results[:2])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("continuation", nargs="?", default="0000111")
    args = parser.parse_args()
    for i, result in enumerate(replay(args.continuation)):
        print(f"b={i}", result)
