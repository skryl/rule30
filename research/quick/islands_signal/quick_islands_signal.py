"""Stream both stationary single-site readers for the Islands program."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick.islands.quick_islands import encode, loader, signals, source


def _window(bits, n):
    value = size = 0
    for bit in bits:
        if bit not in ("0", "1"):
            raise ValueError("expected one binary sample per tick")
        value = (2*value+int(bit)) & ((1 << n)-1)
        size = min(n, size+1)
        yield value if size == n else None


def frames(column):
    """Yield (tick, reply) on each test. Input is only site 1."""
    for t, word in enumerate(_window(column, 6)):
        if word is not None and word >> 1 == 0b11100:
            yield t, word & 1


def hits(column):
    """Yield the tick of each hit. Input is only site 2."""
    for t, word in enumerate(_window(column, 5)):
        if word == 0b10100:
            yield t


@dataclass(frozen=True)
class Readout:
    engine: str
    through: int
    replies: tuple[tuple[int, int], ...]
    alarms: tuple[int, ...]
    changed: tuple[int, ...] | None


def replay(tape, flip=None, written=False, backend="auto"):
    ops = loader(tape)
    if flip is not None and not 0 <= flip < len(ops):
        raise ValueError("no such slot")
    if written and (flip is None or ops[flip][1]):
        raise ValueError("choose a slot without a test for a post-write flip")
    end = 240*(len(ops)+1)
    board = encode(ops, check=True)
    windows = [(i, 1, 5) for i in range(end+1)]

    def scan(tick=None):
        engine, rows = sample(board, windows, backend, flip=None if tick is None else (tick, 7))
        first = "".join(row[0] for row in rows)
        replies = tuple(frames(first))
        alarms = tuple(hits(row[1] for row in rows))
        # Cross-checks have access to the slot clock and the spatial detector.
        # Neither reader above receives them.
        assert tuple(t-1 for t, b in replies if b) == alarms
        assert tuple(t for t, _ in replies) == tuple(240*k+78 for k, (_, b) in enumerate(ops) if b)
        assert tuple(t for t, row in enumerate(rows) if row == "00001") == alarms
        assert signals(ops, end, tick)[0] == alarms
        return engine, first, replies, alarms

    mode, baseline, replies, alarms = scan()
    assert tuple(t for _, t in source(tape)) == alarms
    changed = None
    if flip is not None:
        t = 240*flip+(60 if written else 0)
        mode, edited, replies, alarms = scan(t)
        changed = tuple(i for i, (a, b) in enumerate(zip(baseline, edited)) if a != b)
        assert changed == tuple(i for i, _ in replies if i > t)
    return Readout(mode, end, replies, alarms, changed)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("tape", nargs="?", default="11001100")
    cli.add_argument("--flip", type=int, metavar="SLOT")
    cli.add_argument("--written", action="store_true")
    print(replay(**vars(cli.parse_args())))
