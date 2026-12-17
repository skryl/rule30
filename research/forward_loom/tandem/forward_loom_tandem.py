"""Two stored commands feeding an ordinary stationary Rule 30 writer.

The installer takes the two raw inputs and the later unrestricted suffix.
The tag run is independent. All four ordinary rows and four edited copies
use the same transfer masks, even when the first mark is delayed.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.probe.forward_loom_probe import packed, step, weave
from research.forward_loom.recall.forward_loom_recall import script
from research.forward_loom.seam.forward_loom_seam import commands, source
from research.watch.program.watch_program import WALL, plan


def mask(n, x, y):
    return [((x >> i) & 1, (y >> i) & 1) for i in range(n)]


FRONT = mask(68, 0x3EBD61F6168EE597F, 0x808800000000)
STORE = mask(23, 0x77FF6F, 0)
BACK = mask(35, 0x36FAEE9FB, 0x1000)
TAIL = mask(56, 0xAA678F71F1FFFF, 0x8080000)
PAIRS = FRONT + [(0, 1), (0, 0)] + STORE + BACK + [(1, 0), (0, 0)] + TAIL


def controls(b, c, w):
    if b not in (0, 1) or c not in (0, 1):
        raise ValueError("two binary inputs required")
    load = "00000" + str(int(b))*2 + "00" + str(int(c))*2
    seq = [(v, 0) for v in script(load, 48)]
    for item in PAIRS:
        seq.extend((item, (1, 0)))
    seq.extend((v, 0) for v in plan(commands(w)))
    return seq


def install(b, c, w, size=None):
    seq = controls(b, c, w)
    if size is None:
        size = 31*(320+10*(len(w)+1))
    return weave(seq, size, WALL*((size+154)//155))


def packet(bits):
    if bits & 2:
        return "".join(str((bits >> i) & 1) for i in (3, 4))
    if bits & 12 == 8:
        return "".join(str((bits >> i) & 1) for i in range(4))
    return ""


class Report(NamedTuple):
    first_write: str
    second_write: str
    later_writes: int
    mark_command: int | None
    gap: int | None


def inspect(rows, b, c, w, late=False):
    slots, command, _ = source(f"0{b}0{c}"+w)
    if not late:
        assert rows[405] & 31 == 3+4*b
        assert packet(rows[406]) == slots[1].emitted
    assert rows[525] & 7 == 1+2*(1-b)+4*(1-c)
    assert (rows[526] >> 1) & 1 == b*c
    assert packet(rows[526]) == slots[3].emitted
    assert (rows[527] & 1) == 1-b*c
    expected = None if command is None else (526 if b*c else 640+20*(len(slots)-4))
    gap = next((i for i in range(len(rows)-1) if not (rows[i] | rows[i+1]) & 1), None)
    miss = next((i for i in range(1, len(rows), 2) if not rows[i] & 1), None)
    assert gap == expected
    assert miss == (None if gap is None else gap+1)
    if gap is not None:
        assert (rows[gap] >> 3) & 3 == 3
    for j, item in enumerate(slots[4:]):
        t = 640+20*j
        assert (rows[t+4] & 7) == 4*(item.phase//2)+bool(item.incoming)
        if item.emitted == "0001":
            assert rows[t+20] & 15 == 8
        elif not item.emitted:
            assert not item.incoming
            assert rows[t+20] & 7 == 4*(item.phase//2)
    n = sum(s.emitted == "0001" for s in slots[4:])
    return Report(packet(rows[406]), packet(rows[526]), n, command, gap)


def replay(w="", tail=32):
    """In order 00, 01, 10, 11. Check the interventions in the same run."""
    if tail < 1:
        raise ValueError("missing confirmation tick")
    n = 640+20*(len(w)+1)+tail
    choices = [(0, 0), (0, 1), (1, 0), (1, 1)]
    boards = [packed(install(b, c, w, n+1), 106, n) for b, c in choices]
    rows = [[] for _ in boards]
    for t in range(n+1):
        if t in (268, 454):
            k = 15 if t == 268 else 10
            assert len({(x >> t) % (1 << (n+k+1-t)) for x in boards}) == 1
        if t == 405:
            for i in (1, 3):
                boards.append(boards[i] ^ (1 << (n+2)))
                rows.append(rows[i].copy())
        if t == 525:
            for site in (1, 2):
                boards.append(boards[3] ^ (1 << (n+site)))
                rows.append(rows[3].copy())
        for hist, x in zip(rows, boards):
            hist.append((x >> n) & 31)
        boards = [step(x) for x in boards]
    reports = [inspect(hist, b, c, w, i >= 6) for i, (hist, (b, c)) in
               enumerate(zip(rows, choices+[(1, 1), (0, 1), (0, 1), (1, 0)]))]
    assert reports[4] == reports[3] and reports[5] == reports[1]
    assert reports[6][1:] == reports[1][1:] and reports[7][1:] == reports[2][1:]
    return tuple(reports[:4])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("continuation", nargs="?", default="0000111")
    args = parser.parse_args()
    for i, report in enumerate(replay(args.continuation)):
        print(f"{i:02b}", report)
