"""Stationary tests for Rule 30 writes at the fourth data site."""
import argparse
from dataclasses import dataclass

from research.general.lamp_loop.lamp_loop import CLOCKED, require
from research.general.lamp_nand.lamp_nand import evolve
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


SHARP = 0x595D0E7B
OVERWRITE = 0xF57BF57BF57F777EF57BF57BF57F777EF57BF57BF57F777EF57FF57BF57F757F


def advance(x, n=8):
    for t in range(n):
        x = evolve(t, x)
    return x


def switches(x):
    return bool((x ^ advance(x)) & 8)


def build_tables():
    """Generate the two Boolean tables once, independent of word or date."""
    overwrite = sum(1 << i for i in range(256) if switches(11 + 16*i))
    full = sum(1 << i for i in range(2048) if switches(3*(i & 1) + 4*(i >> 1)))
    return overwrite, full


SWITCH = build_tables()[1]


def write(row):
    """Use sites 1..12 only, on a strip sampled from site -7."""
    return row[8:12] == "1101" and bool(OVERWRITE >> int(row[12:20][::-1], 2) & 1)


def change(row, compact=False):
    """Use clocks -7,-6 or the compact clocks -6,-5,-4,-1, then 1,3..12."""
    clock = row[1:4] == "101" and row[6] == "0" if compact else row[:2] == "11"
    address = int(row[10:20][::-1] + row[8], 2)
    return clock and bool(SWITCH >> address & 1)


def pool():
    """Permit a fresh arbitrary eastern neighbor at every tick of the strip."""
    live = set(range(11, 4096, 16))
    counts = []
    for t in range(57):
        if t % 8 == 0:
            counts.append(len(live))
            for x in live:
                require(x & 9 == 9, t, "register or data ceased to be high")
            live = {x for x in live if x % 16 != 11 or not switches(x)}
        live = {evolve(t, x | (b << 12)) & 4095 for x in live for b in (0, 1)}
    if live:
        raise ValueError("strip did not empty")
    return counts


def samples(word, end, backend="auto", flips=()):
    """Return a single unedited cone unless a comparison is explicitly requested."""
    _, rows = orbits.sample(seed(word), ((t, -7, 20) for t in range(end+1)), backend, flips=flips)
    return rows


@dataclass(frozen=True)
class Stream:
    transfers: tuple
    writes: tuple
    changes: tuple


def replay(word=SHARP, rounds=192, backend="auto"):
    """Check the local detectors on all rows and compare with later physical values."""
    if rounds < 1:
        raise ValueError("expected a positive number of rounds")
    end = 8*rounds
    rows = samples(word, end+65, backend)
    starts, commits, edges = [], [], []
    for t in range(end):
        row = rows[t]
        signal = row[8:12] == "1101"
        edge = t % 8 == 0 and row[11] != rows[t+8][11]
        require(edge == change(row) == change(row, True), t, "switch detector")
        require(write(row) == (signal and edge), t, "overwrite detector")
        if signal:
            starts.append(t)
            for i in range(8):
                at = t + 8*i
                require(rows[at][11] == "1" and rows[at+1][1:9] == CLOCKED and
                        rows[at+7][7:10] == "001", at, "short hold interval")
                if write(rows[at]):
                    break
            else:
                raise ValueError((t, "transfer did not produce an overwrite"))
        if write(row):
            commits.append(t)
            require(rows[t+4][9] == "1" and rows[t+8][8:10] == "11" and
                    rows[t+8][11] == "0", t, "overwrite path")
        if edge:
            if edges:
                require(row[11] != rows[edges[-1]][11], t, "nonalternating switch")
            edges.append(t)
    return Stream(tuple(starts), tuple(commits), tuple(edges))


def example(backend="auto"):
    """The delayed write and two independent comparisons at capture and writeback."""
    rows = samples(SHARP, 81, backend)
    capture = samples(SHARP, 81, backend, [(60, 2)])
    restore = samples(SHARP, 81, backend, [(64, 4)])
    require(rows[0][8:12] == "1101" and all(not write(r) for r in rows[:56]), 0, "delay")
    require(write(rows[56]) and rows[60][9] == rows[56][11] == "1", 56, "launch")
    require(rows[64][11] == "0" and capture[64][11] == "1", 64, "data restoration")
    require(rows[64][8:10] == "11" and capture[64][8:10] == "00", 64, "copies")
    require(capture[65][1:9] != CLOCKED and capture[73][1:9] == CLOCKED, 65, "capture timing")
    require(rows[65][1:9] == restore[65][1:9] == CLOCKED and rows[65][12] != restore[65][12],
            65, "command did not change")
    require(rows[71][7:10] == "000" and restore[71][7:10] == "001", 71, "gate")
    require(rows[73][1:9] != CLOCKED and restore[73][1:9] == rows[81][1:9] == CLOCKED,
            73, "wrong start time")
    return tuple(rows[8*i][8:13] for i in range(9))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--word", type=lambda s: int(s, 0), default=SHARP)
    cli.add_argument("--rounds", type=int, default=192)
    cli.add_argument("--example", action="store_true", help="run the two diagnostics on the sharp word")
    args = cli.parse_args()
    if args.example:
        print(f"Live prefixes at round boundaries {pool()}.")
        print(f"Successive physical prefixes {example()}.")
        return
    events = replay(args.word, args.rounds)
    print(f"First ten high transfers {events.transfers[:10]}.")
    print(f"First ten overwrite launches {events.writes[:10]}.")
    print(f"First ten switches {events.changes[:10]}.")


if __name__ == "__main__":
    main()
