"""Run a repeated gate and reset, optionally ending at the stationary Intake writer."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.intake.forward_loom_braid_intake import program, west
from research.forward_loom.rejoin.forward_loom_rejoin import lead
from research.forward_loom.seam.forward_loom_seam import source
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

READ = {"nor": 247469, "or": 5352435, "keep": 4630529, "imply": 4631039}
TABLE = {"nor": 1, "or": 14, "keep": 4, "imply": 11}
RESET = 790516


def station(d, b):
    return word(21010+8192*d+b, 15)


def board(old, bits, modes, *, east="", right="0", finish=None, backend="auto"):
    """A finite patch. With finish=(mode, suffix), the receiver is fixed at 0."""
    modes = tuple(modes)
    n = len(modes)
    if old not in (0, 1) or len(binary(bits)) != n+1:
        raise ValueError("supply one initial memory bit and one more pin than modes")
    if any(m not in READ for m in modes) or (finish and finish[0] not in READ):
        raise ValueError("unknown read mode")
    y = width = ticks = start = 0
    target = ""
    for m, fresh in zip(modes, bits[1:]):
        y = _evolve((y << 23) | READ[m], 17)
        y = _evolve((y << 22) | (RESET + int(fresh)), 12)
        width += 45
        ticks += 29
    if finish:
        mode, suffix = finish
        y = _evolve((y << 23) | READ[mode], 17)
        width += 23
        ticks += 17
        start = 117+16*n
        target = west(suffix)+program(12, backend)
    tape = preload(target+word(y, width), ticks, (0,), backend) if ticks else ""
    return Row(tape+station(old, int(bits[0]))+binary(east), start-len(tape), right=right)


@dataclass(frozen=True)
class Round:
    tick: int
    site: int
    old: int
    pin: int
    mode: str
    output: int
    saved: int


@dataclass(frozen=True)
class Trace:
    backend: str
    rounds: tuple[Round, ...]
    memory: int
    pin: int
    arrival: int | None
    earlier_gap: int | None
    gap: int | None
    writes: int | None


def replay(old, bits, modes, *, east="", right="0", finish=None, flip=None, backend="auto"):
    """A diagnostic flip chooses (round index, 'old' | 'pin' | 'live')."""
    modes = tuple(modes)
    n = len(modes)
    row = board(old, bits, modes, east=east, right=right, finish=finish, backend=backend)
    start = 117+16*n if finish else 0
    edit = None
    if flip is not None:
        i, port = flip
        if i not in range(n) or port not in ("old", "pin", "live"):
            raise ValueError("select a pin of a complete round")
        dt, dx = {"old": (0, 13), "pin": (0, 0), "live": (17, 2)}[port]
        edit = 29*i+dt, start-16*i+dx
    windows = []
    for i in range(n):
        t, j = 29*i, start-16*i
        windows += [(t, j-23, 38), (t+17, j-28, 31)]
    windows.append((29*n, start-16*n, 15))
    arrival = None
    if finish:
        mode, suffix = finish
        arrival = 29*n+17
        windows.append((29*n, 94, 23))
        end = arrival+154+20*(len(suffix)+1)+64
        windows.extend((t, 0, 1 if t < arrival else 120 if t == arrival else 14)
                       for t in range(end+1))
    name, samples = sample(row, sorted(windows), backend=backend, flip=edit)
    raw = dict(zip(sorted(windows), samples))
    rounds = []
    d = old
    for i, m in enumerate(modes):
        t, j = 29*i, start-16*i
        b = int(bits[i])
        if raw[t, j-23, 38] != word(READ[m], 23)+station(d, b):
            raise AssertionError(("entry", i))
        d ^= int(flip == (i, "old"))
        b ^= int(flip == (i, "pin"))
        value = TABLE[m] >> (2*d+b) & 1
        if raw[t+17, j-28, 31] != word(RESET+int(bits[i+1]), 22)+word(18+256*value, 9):
            raise AssertionError(("read", i))
        saved = value ^ int(flip == (i, "live"))
        rounds.append(Round(t, j, d, b, m, value, saved))
        d = saved
    b = int(bits[-1])
    if raw[29*n, start-16*n, 15] != station(d, b):
        raise AssertionError("last station")
    earlier = gap = writes = None
    if finish:
        mode, suffix = finish
        if raw[29*n, 94, 23] != word(READ[mode], 23):
            raise AssertionError("final read command")
        value = TABLE[mode] >> (2*d+b) & 1
        if raw[arrival, 0, 120][111:120] != word(18+256*value, 9):
            raise AssertionError("writer entry")
        col = [raw[t, 0, 1 if t < arrival else 120 if t == arrival else 14] for t in range(end+1)]
        earlier = next((t for t in range(arrival) if col[t][0] == col[t+1][0] == "0"), None)
        gap = next((t for t in range(arrival, end) if col[t][0] == col[t+1][0] == "0"), None)
        slots, mark, _ = source(lead(value)+suffix)
        expected = None if mark is None else arrival+154+20*(len(slots)-63)
        if gap != expected:
            raise AssertionError(("detector", gap, expected))
        writes = 0
        for i, slot in enumerate(slots[63:]):
            if slot.emitted == "0001":
                if col[arrival+174+20*i][:4] != "0001":
                    raise AssertionError(("writer", i))
                writes += 1
    return Trace(name, tuple(rounds), d, b, arrival, earlier, gap, writes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0011010")
    parser.add_argument("--modes", default="nor,or,keep,imply,nor,nor")
    parser.add_argument("--old", type=int, default=0)
    parser.add_argument("--finish", metavar="SUFFIX")
    args = parser.parse_args()
    modes = args.modes.split(",") if args.modes else []
    finish = None if args.finish is None else ("nor", args.finish)
    print(replay(args.old, args.bits, modes, finish=finish))


if __name__ == "__main__":
    main()
