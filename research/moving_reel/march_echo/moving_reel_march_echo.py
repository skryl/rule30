"""Repeated Rule 30 recovery of a bit after both visible FIFO slots are cleared."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.moving_reel.march_fifo.moving_reel_march_fifo import EMIT, FIRST, FRONT, KEEP, PAIR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


COMMANDS = (KEEP, KEEP)+(FIRST, EMIT[0], KEEP, KEEP, KEEP)*11
ARCHIVE = (
    0x33db6e90a96172153bb92b67dc953f0e3b3c8713523d83cf38840979d74f98f7,
    0x7810344dc09cbf4a674048e764b3ed0e3b3c8713523d83cf38840979d74f98f7,
)
PERIOD = 1573
STEP = 673


def walk(x):
    for _ in range(91):
        yield x & 3
        x ^= (x >> 1) | (x >> 2)
    yield x


def reload_word(x):
    return 0x3a1 | (list(walk(x))[-1] & ((1 << 73)-1)) << 23


def layer(west):
    """Add 764 cells of the common west. The payload is never inspected."""
    data = bytearray((0x3a1 >> j) & 1 for j in reversed(range(23)))+west
    for u in reversed(list(walk(ARCHIVE[0]))[:-1]):
        b, c = u & 1, u >> 1
        for i, last in enumerate(data):
            b, c = last ^ (b | c), b
            data[i] = b
    for q, h, e in reversed(COMMANDS):
        result = bytearray((h >> j) & 1 for j in reversed(range(13)))
        for last in data:
            result.append(q & 1)
            q, e = (q | e) ^ (q >> 1) ^ (last << 25), q
        data = result
    return data


def install(b, width):
    """Materialize a finite cone of the same infinite seed at any requested width."""
    if b not in (0, 1) or width < 0:
        raise ValueError("use one binary input and a nonnegative width")
    data = bytearray()
    while len(data) < width:
        data = layer(data)
    prefix = "".join(str(j) for j in data[:width][::-1])
    return Row(prefix+f"{0x94577|(b << 11):024b}"[::-1], -width, "0", "0")


class Reading(NamedTuple):
    backend: str
    ports: str
    final_tick: int
    final_origin: int


def replay(b, rounds, backend="auto", *, edit=None):
    """Edit toggles the cell 137 positions into one generated archive."""
    if rounds < 1 or (edit is not None and not 0 <= edit < rounds):
        raise ValueError("replay at least one round and edit only a generated archive")
    row = install(b, rounds*(PERIOD+STEP)+16)
    windows = []
    for n in range(rounds):
        for i in range(len(COMMANDS)):
            t = PERIOD*n+26*i
            j = -STEP*n-13*i
            windows.append((t, j-13, 37))
            windows += [(t+s, j-14, 1) for s in range(26)]
        windows.append((PERIOD*n+1482, -STEP*n-741, 255))
        windows.append((PERIOD*(n+1), -STEP*(n+1), 96))
    change = None if edit is None else (PERIOD*edit+1482, -STEP*edit-604)
    name, samples = sample(row, windows, backend, flip=change)
    values = iter(samples)
    ports = []
    for n in range(rounds):
        records = []
        for q, h, _ in COMMANDS:
            raw = int(next(values)[::-1], 2)
            assert raw & 8191 == h
            assert "".join(next(values) for _ in range(26)) == f"{q:026b}"[::-1]
            records.append(raw >> 13)
        for i in range(11):
            j = 2+5*i
            expected = b if i == 0 else 2*b if i == 1 else 0
            assert records[j] == PAIR[expected]
            assert records[j+1] == FRONT[expected]
            assert (records[j+2] >> 12) & 1 == (expected & 1)
        ports.append(str((records[4] >> 12) & 1))
        archive = int(next(values)[::-1], 2)
        assert archive == ARCHIVE[b]
        if n == edit:
            archive ^= 1 << 137
            b ^= 1
        fresh = int(next(values)[::-1], 2)
        assert fresh == reload_word(archive)
        assert (fresh >> 23) & 1 == b
    return Reading(name, "".join(ports), PERIOD*rounds, -STEP*rounds)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("rounds", type=int)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print(replay(args.bit, args.rounds, edit=args.edit))
