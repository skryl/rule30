"""Two generated Needle singletons feeding one periodic Rule 30 station."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.pulse_gap.double_relay_bobbin_track_pulse_gap import visits
from research.double_relay_bobbin_track.pulse_loop.double_relay_bobbin_track_pulse_loop import install

RULES = ("1", "0", "10")
BASES = (9, 181)
RANKS = (3, 2, 0)


def board(a, b, right="0"):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two input bits required")
    word = 66 + ((78 ^ (8*a)) << 8) + ((78 ^ (8*b)) << 180)
    return install(f"{word >> 2:01340b}"[::-1], right=right)


@dataclass(frozen=True)
class Walk:
    dates: tuple[int, ...]
    heads: tuple[int, ...]
    append_tick: int
    mask: int


def needle(scene):
    """Needle.walk through three commands. Each row is one binary strobe."""
    extent, date = 2, 0
    heads, dates = [], []
    for k in range(3):
        dates.append(2+2*date)
        bit = scene[date][k]
        heads.append(bit)
        if k == 2:
            break
        issued = RULES[k] if bit else ""
        next_extent = extent + len(issued)
        due = (2*k+1) << next_extent
        kept = date - ((2*k) << extent)
        kept -= kept % (2 << k)
        for i, value in enumerate(issued, extent):
            mask = scene[due][i]
            append_tick = 2+2*due
            kept += (int(value) ^ mask) << i
        extent = next_extent
        date = ((2*k+2) << extent) + kept
    return Walk(tuple(dates), tuple(heads), append_tick, mask)


def decode(column):
    one, equal = int(column[885]), int(column[1335])
    return 1-one, one ^ equal


@dataclass(frozen=True)
class Replay:
    walks: tuple[Walk, Walk]
    column: str
    pins: tuple[int, int]
    generated: tuple[int, int]
    completion: int


def replay(a, b, *, c=None, d=None, right="0"):
    """Record the heads before any diagnostic write and run the whole cone."""
    if any(z is not None and z not in (0, 1) for z in (c, d)):
        raise ValueError("invalid replacement")
    row = board(a, b, right)
    horizon = 1342
    x = sum(row[i] << (i+horizon) for i in range(-horizon, horizon+4))
    scenes = [[], []]
    column = []
    gates = []
    for t in range(horizon+1):
        origin = horizon-t
        if 2 <= t <= 74 and t % 2 == 0:
            for signal, base in zip(scenes, BASES):
                signal.append(tuple(x >> (horizon+base+i) & 1 for i in RANKS))
        if t == 74:
            for signal, base, value in zip(scenes, BASES, (c, d)):
                if value is not None:
                    x ^= (signal[-1][2] ^ value) << (horizon+base)
            pins = tuple(x >> (horizon+base) & 1 for base in BASES)
        if t in (884, 1334):
            gates.append(x >> (origin+3) & 1)
        column.append(str(x >> (origin+2) & 1))
        x ^= (x >> 1) | (x >> 2)
    walks = tuple(needle(s) for s in scenes)
    column = "".join(column)
    heard = visits(column)
    if [v.start for v in heard] != list(range(0, 1333, 18)):
        raise AssertionError("primary detector did not remain locked")
    if tuple(gates) != (heard[49].data, heard[74].data) or decode(column) != pins:
        raise AssertionError("raw delivery mismatch")
    return Replay(walks, column, pins, tuple(gates), heard[74].last)


def main():
    parser = ArgumentParser(description=__doc__)
    for label in ("a", "b", "--c", "--d"):
        parser.add_argument(label, choices=[0, 1], type=int)
    rec = replay(**vars(parser.parse_args()))
    for base, walk in zip(BASES, rec.walks):
        print("source", base, walk)
    print("received", decode(rec.column), "gates", rec.generated, "completion", rec.completion)


if __name__ == "__main__":
    main()
