"""First of two live phase-zero candidates on one fixed layout.

The initial tape is a0b. Two independent singleton cells select a,b.
The alarm reads only the absolute pair at sites 0 and 1 on every tick.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, lay, verify_safe
from research.watch_head_canal.common.watch_head_canal_common import request

PROGRAM = Program(("1", ""))
PREFIX = 0x5F50982F329C
INPUTS = ("000", "001", "100", "101")


def install(n, word):
    if word not in INPUTS:
        raise ValueError("expected a0b")
    upper = evolve(0x8131, 2*launch(0, word))
    return lay(n, PREFIX | upper << 48)


@dataclass(frozen=True)
class Record:
    word: str
    initial: tuple[int, int]
    later: tuple[int, int, int]
    edited: bool
    rejections: int | None
    first: int | None


def replay(n, word, force=None, backend="auto"):
    row = install(n, word)
    if force not in (None, 0, 1):
        raise ValueError("expected binary later pin")
    p, a, b = 41*n, int(word[0]), int(word[2])
    v = b if force is None else force
    ready = a or (b and v)
    time = 297 if a else 583
    count = 22 if a else 44
    check = time if ready else 533
    windows = {(t, 0, 2) for t in range(check+129*n+1)}
    windows.update((t, p, 2) for t in range(check))
    windows.update((4+13*i, p+1, 8) for i in range((check-4)//13+1))
    windows.update(((0, p+60, 1), (54, p+103, 1)))
    if ready:
        windows.update((time+129*i, p-41*i, 17) for i in range(n+1))
    else:
        windows.add((check, p+1, 11))
    windows = sorted(windows)
    name, data = sample(row, windows, backend, flip=(54, p+103) if v != b else None)
    values = dict(zip(windows, data, strict=True))
    if int(values[0, p+60, 1]) != 1-a or int(values[54, p+103, 1]) != b:
        raise AssertionError("incorrect tap")
    if any(values[t, p, 2] == "01" for t in range(check)):
        raise AssertionError("early local contact")
    for i in range((check-4)//13+1):
        z = int(values[4+13*i, p+1, 8][::-1], 2)
        if z % 8 != 3 or request(z) != (ready and i == count):
            raise AssertionError(("unexpected probe", i, z))
    if ready:
        for i in range(n+1):
            if int(values[time+129*i, p-41*i, 17][::-1], 2) != PACKET << 1:
                raise AssertionError(("incorrect packet", i))
    elif int(values[check, p+1, 11][::-1], 2) not in SAFE:
        raise AssertionError("missing permanent lock")
    first = next((t for t in range(check+129*n+1) if values[t, 0, 2] == "01"), None)
    if first != (time+129*n if ready else None):
        raise AssertionError("unexpected stationary hit")
    return name, Record(word, (p+60, 1-a), (54, p+103, v), b != v,
                        count if ready else None, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("separation", type=int, nargs="?", default=13)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    verify_safe()
    for w in INPUTS:
        print(*replay(args.separation, w, None, args.backend))
        if args.diagnostic:
            print(*replay(args.separation, w, 1-int(w[2]), args.backend))
