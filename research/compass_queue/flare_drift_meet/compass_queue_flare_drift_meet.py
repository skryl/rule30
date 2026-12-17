"""A literal signal crossing an unbounded number of Drift laps."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift.compass_queue_flare_drift import LEFT, RIGHT, OFFSETS, bit, natural
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def install(word):
    """One active-low site per input letter, including every later letter."""
    data = [bit(38+597+i) for i in range(858*len(binary(word))+2)]
    for k, b in enumerate(word, 1):
        data[858*k] = str(1-int(b))
    return Row("".join(data), 597, LEFT, RIGHT)


def contact(i, q=0):
    return 572*natural(i)+11, 593+572*i+858*natural(q)


def date(p):
    return 1194+1716*natural(p)


@dataclass(frozen=True)
class Meeting:
    first: int | None
    pins: str
    raw_keys: tuple[tuple[int, int], ...]
    through: int


def keys(s):
    return sum(int(s[i]) << j for j, i in enumerate(OFFSETS))


def observe(word, backend="auto"):
    row = install(word)
    end = date(len(word))+33
    windows = [(u, 2, 1) for u in range(end+1)]
    windows += [(*contact(i), 1) for i in range(len(word)+1)]
    windows += [(286*j+d, 584+286*j+d, 15)
                for j in range(2*len(word)+1) for d in range(2)]
    windows.sort()
    _, raw = sample(row, windows, backend)
    cells = dict(zip(windows, raw, strict=True))
    column = "".join(cells[t, 2, 1] for t in range(end+1))
    alarm = first_end(column, "00")
    pins = "".join(cells[(*contact(i), 1)] for i in range(len(word)+1))
    pairs = tuple(tuple(keys(cells[t+d, 584+t+d, 15]) for d in range(2))
                  for t in range(0, 572*len(word)+1, 286))

    # Only here inspect where the first high occurred in the source.
    p = word.find("1")+1
    if alarm != (date(p) if p else None):
        raise AssertionError((word, alarm))
    if column[:alarm] != (BEAT*(end//11+1))[:end+1][:alarm]:
        raise AssertionError("early clock failure")
    if pins.find("1") != (p if p else -1):
        raise AssertionError(pins)
    if any(k != (15, 0) for k in (pairs[:2*p] if p else pairs)):
        raise AssertionError("early change to the moving reader")
    if p and pairs[2*p] != (15, 8):
        raise AssertionError("unexpected crossing keys")
    return Meeting(alarm, pins[:p+1] if p else pins, pairs[:2*p+1] if p else pairs, end)


def change(word, i, q=0, backend="auto"):
    """Flip a single pin. The extra lane q is 858q cells farther east."""
    row = install(word)
    end = date(max(len(word), q+i))+110
    return first(row, "00", end, backend, site=2, flip=contact(i, q), vertical=True)[1]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(observe(args.word, args.backend))
    for j in range(1, len(args.word)+1):
        print("flip", contact(j), "first 00", change(args.word, j, backend=args.backend))
        if args.word[j-1] == "1":
            break
