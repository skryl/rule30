"""A moving test that suppresses every later mark after either single edit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_trill.compass_bell_crest_tempo_field_carry_trill import (
    PERIOD, STATION, chime, digits, install, tape, transfers,
)
from research.general.orbits.orbits import sample


def scan(cells, ticks, flip=None):
    """Advance a complete finite light cone starting at the raw handoff."""
    origin = ticks+32
    if len(cells) < 2*origin+1:
        raise ValueError("incomplete cone")
    state = int(cells[::-1], 2)
    x, pending = origin, 0
    results = []
    reading = None
    for t in range(ticks):
        def bit(i):
            return (state >> (x-t+i)) & 1

        if reading and t == reading[0]+reading[3]:
            a = reading[2]
            results.append((*reading, bit(0), bit(-2 if a else -32)))
            reading = None
        if pending:
            x += 1
            pending -= 1
        else:
            key = tuple(bit(-i) for i in (1, 2, 3, 6, 8))
            if t >= 15 and key in ((0, 0, 1, 1, 1), (1, 0, 1, 0, 1), (1, 0, 1, 1, 0)):
                if reading:
                    raise AssertionError("overlapping launches")
                a = bit(int(key[-1] == 0))
                reading = t, 8081+x-origin, a, 1 if a else 3
            if (bit(0), bit(-1), bit(-2), bit(-5)) == (1, 1, 0, 0):
                x += 1
                pending = 2
        if flip is not None and flip[0] == t:
            state ^= 1 << (origin+flip[1]-8081-t)
        state ^= (state >> 1) | (state >> 2)
    return tuple(results)


@dataclass(frozen=True)
class Result:
    backend: str
    handoff: int
    pairs: tuple
    edit: int | None
    changed: tuple


def replay(word, cycles=5, *, edit=None, backend="auto", switch=False):
    controls = tape(tuple(digits(word)))
    n = len(controls)+1
    start = PERIOD*n+9184+168043
    if cycles < 1:
        raise ValueError("expected a positive number of cycles")
    ticks = 30*(cycles+1)
    radius = ticks+32
    row = install(controls, n+1, backend, stop=start+ticks+1)
    flips = [(8614, -8577)] if switch else []
    windows = [(t, STATION, 1) for t in range(start)]
    windows.append((start, 8081-radius, 2*radius+1))
    mode, data = sample(row, windows, backend, flips=flips)
    cells = data.pop()
    starts = tuple(transfers("".join(data)))
    if starts != (start,):
        raise AssertionError(("bad handoff", starts))
    pairs = scan(cells, ticks)
    live = chime.source(controls, n+2+3*cycles)
    expected = []
    for j, (_, a, b) in enumerate(live[n+1:]):
        a ^= int(switch)
        k, i = divmod(j+2, 3)
        expected.append((30*k+(0, 11, 15)[i], 8081+3*k, a, 1 if a else 3, b, a & b))
    if tuple(expected) != pairs:
        raise AssertionError(("bad moving readings", expected, pairs))
    changed = ()
    if edit is not None:
        if not 0 <= edit < cycles:
            raise ValueError("intervention outside the replay")
        index = 3*edit+1
        t, x, a, d, b, mark = pairs[index]
        if not mark:
            raise ValueError("expected a positive moving test")
        first = scan(cells, ticks, (t, x))
        second = scan(cells, ticks, (t+1, x))
        changed = pairs[:index+1]+tuple(
            (u, z, 1-c, 4-wait, value, 0) for u, z, c, wait, value, _ in pairs[index+1:]
        )
        if first != changed or second != changed:
            raise AssertionError(("bad post-edit readings", changed, first, second))
    return Result(mode, starts[0], pairs, edit, changed)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--cycles", type=int, default=5)
    cli.add_argument("--edit", type=int)
    cli.add_argument("--switch", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, args.cycles, edit=args.edit, switch=args.switch, backend=args.backend))
