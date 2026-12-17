"""Distinguish a generator signal from the later generated Queue tap.

Use the same Priority row with marked phase one. Flipping the actual
generated site anywhere between write and read preserves first arrival.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import SAFE, verify_safe
from research.watch_head_canal.priority.watch_head_canal_priority import INPUTS, PROGRAM, install


@dataclass(frozen=True)
class Copy:
    word: str
    write: tuple[int, int, int] | None
    read: tuple[int, int, int] | None
    edit: int | None
    first: int | None


def replay(n, word, edit=None, backend="auto"):
    if n < 428:
        raise ValueError("expected at least 428 stations for the post-mark comparison")
    row = install(n, word)
    a, b = int(word[0]), int(word[2])
    states = list(PROGRAM.states(word, 3))
    if len(states) != 4 or states[-1] != (1, "1"*(a+b)):
        raise AssertionError("wrong generated tape")
    times = tuple(2*(launch(3*i, w)-launch(0, word)) for i, (_, w) in enumerate(states))
    birth = times[1] if a else times[3]
    read = times[3]
    target = (297 if a else 583)+129*n if a or b else None
    stop = target or 900
    upper = int(row.data[::-1], 2)
    offset = (upper ^ evolve(upper, 2048)).bit_length()
    if offset != (39 if a and b else 42 if a else 43):
        raise AssertionError("wrong tap 10")
    ray = 41*n+offset
    flip = None
    if edit is not None:
        if edit == "write" and not target:
            raise ValueError("no generated symbol on 000")
        if edit == "write":
            edit = birth
        elif edit == "read":
            edit = read
        if not isinstance(edit, int) or not birth <= edit <= read:
            raise ValueError("edit outside write through read")
        flip = edit, ray+edit
    windows = {(t, 0, 2) for t in range(stop+1)}
    windows.update((t, ray+t, 1) for t in (birth, read))
    if target is None:
        windows.add((377, 41*n+1, 11))
    windows = sorted(windows)
    name, data = sample(row, windows, backend, flip=flip)
    values = dict(zip(windows, data, strict=True))
    first = next((t for t in range(stop+1) if values[t, 0, 2] == "01"), None)
    if first != target:
        raise AssertionError("incorrect first detector tick")
    if not target:
        if int(values[377, 41*n+1, 11][::-1], 2) not in SAFE:
            raise AssertionError("missing lock")
        return name, Copy(word, None, None, edit, None)
    x = int(values[birth, ray+birth, 1])
    y = int(values[read, ray+read, 1]) ^ (edit == read)
    if x != (a and not b) or y != ((a and b) ^ (edit is not None)):
        raise AssertionError("unexpected generated tap polarity")
    return name, Copy(word, (birth, ray+birth, x), (read, ray+read, y), edit, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("separation", type=int, nargs="?", default=428)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    verify_safe()
    for w in INPUTS:
        print(*replay(args.separation, w, None, args.backend))
        if args.diagnostic:
            for kind in (("write", "read") if w != "000" else ("read",)):
                print(*replay(args.separation, w, kind, args.backend))
