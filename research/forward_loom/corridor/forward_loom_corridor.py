"""Uniform paired inputs and two continuously watched Rule 30 alarms."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits import orbits
from research.forward_loom.latch.forward_loom_latch import SOURCE
from research.general.rule30.rule30 import Row, binary

RAW = 0x1EB160453661DBA76491727FF63F00268300
PERIOD = "".join(str((RAW >> ((70+i) % 141)) & 1) for i in range(141))
SPACE = "1000101"
TIME = "00111001"


def pairs(data):
    data = binary(data)+"0"*(len(data) % 2)
    return list(zip(data[::2], data[1::2]))


def payload(data):
    """The two letters control two separate appends."""
    return "".join(a+"00"+b+"10" for a, b in pairs(data))


def tile(a, b):
    return PERIOD[:68]+str(1-int(a))+PERIOD[69:71]+b+PERIOD[72:]


def encode(data):
    """Each letter controls exactly one cell. The start uses only length."""
    raw = "".join(tile(a, b) for a, b in pairs(data))
    return Row(raw, len(raw), PERIOD[::-1], PERIOD)


@dataclass(frozen=True)
class Result:
    backend: str
    width: int
    outputs: str
    mark: int | None
    spatial: int | None
    temporal: int | None
    through: int


def inspect(row, through, *, backend="auto", ports=()):
    """Sample through a fixed deadline, with no external arming signal."""
    apertures = [(t, -6, 7) for t in range(through+1)]
    pins = [(6, p-3, 1) for p in ports]
    windows = sorted(apertures+pins)
    runner, values = orbits.sample(row, windows, backend)
    cells = dict(zip(windows, values))
    words = [cells[w] for w in apertures]
    spatial = next((t for t, w in enumerate(words) if w == SPACE), None)
    temporal = "".join(w[-1] for w in words).find(TIME)
    return (runner, "".join(cells[w] for w in pins), spatial,
            temporal+7 if temporal >= 0 else None)


def replay(data, *, backend="auto"):
    """Replay a complete light cone. The source is run separately afterward."""
    row = encode(data)
    m = len(pairs(data))
    through = 47*(12*m+6)
    ports = [141*(m+k)+71 for k in range(m)]
    runner, pins, space, time = inspect(row, through, backend=backend, ports=ports)
    assert pins == "".join(max(a, b) for a, b in pairs(data))
    source = SOURCE.states(payload(data), 12*m+6)
    mark = next((t for t, (j, w) in enumerate(source)
                 if j == 2 and w.startswith("1")), None)
    assert space == time == (47*(mark+1) if mark is not None else None)
    return Result(runner, len(row.data), pins, mark, space, time, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="00000101")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(f"Initial tape {payload(args.word)!r}")
    print(replay(args.word, backend=args.backend))
