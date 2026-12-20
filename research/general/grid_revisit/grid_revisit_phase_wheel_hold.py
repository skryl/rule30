"""Run a two-bit program, then retain both raw bits on one fixed western stock."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.turn import hidden_tile_turn as turn

PERIOD = 40596


@lru_cache(maxsize=34)
def period(p):
    return "".join(f"{wheel.layers(1)[(p+13*k)%34]:01194b}"[::-1] for k in reversed(range(34)))


def idle(p, n):
    block = period(p%34)
    copies, rem = divmod(n, PERIOD)
    return (block[-rem:] if rem else "")+block*copies


def offsets():
    """First 010 in each sixth of every plate."""
    word = 0
    for p, value in enumerate(wheel.layers(1)):
        data = f"{value:01194b}"[::-1]
        for b in range(6):
            pos = data[199*b:199*(b+1)].index("010")
            word |= pos << (8*(6*p+b))
    return word


def restore(data, p, ticks):
    """Recover the finite deviation from the infinite idle field.

    Two inverse radii of coincident bits suffice. Farther west, left
    permutivity fixes one more bit from these and the common target.
    """
    if not data:
        return ""
    clock = "".join(str(wheel.pair(p+t)) for t in range(ticks))
    extra = 10*ticks
    while True:
        size = len(data)+extra
        target = idle(p+ticks, size)[:extra]+data
        raw = turn._inverse(target, ticks, clock)[-size:]
        stock = idle(p, size)
        if raw[:2*ticks] == stock[:2*ticks]:
            start = next((j for j, (x, y) in enumerate(zip(raw, stock)) if x != y), size)
            return raw[start:]
        if extra >= 204*ticks:
            raise AssertionError("the inverse did not resynchronize")
        extra = min(2*extra, 204*ticks)


@lru_cache(maxsize=4)
def west(program):
    if set(program)-wheel.INSTRUCTIONS.keys():
        raise ValueError("expected a word over +rm")
    data = ""
    for op in reversed(program):
        for name in ("third", wheel.INSTRUCTIONS[op], "first"):
            a, _, ticks, _ = wheel.PARTS[name]
            p = wheel.EDGES[a][0]
            data = restore(data, p+13, ticks)+f"{wheel.plate(name):01194b}"[::-1]
    if len(data) > 530335*len(program):
        raise AssertionError("outside the certified program budget")
    # Whole copies make the left period identical at every patch boundary.
    size = ((len(data)+PERIOD-1)//PERIOD)*PERIOD
    return idle(30, size)[:size-len(data)]+data


def install(i, program):
    if i not in range(4):
        raise ValueError("state must be one of 0, 1, 2, 3")
    data = west(program)
    return Row(data+f"{wheel.cap(i):0122b}"[::-1], -len(data), period(30)[::-1], "0")


@dataclass(frozen=True)
class Report:
    engine: str
    programmed: tuple[int, ...]
    held: tuple[int, ...]
    raw: tuple[tuple[int, int, str], ...]


def replay(i, program, returns=2, *, flip=None, backend="auto"):
    if returns < 0 or (flip is not None and flip not in range(len(program))):
        raise ValueError("invalid number of returns or slot for the diagnostic")
    data = install(i, program)
    windows = []
    for k in range(len(program)):
        t, j = 2647*k, -935*k
        windows.extend([(t+35, j+33, 2), (t+117, j-3, 2)])
    for k in range(returns+1):
        windows.append((2647*len(program)+1776*k+35, -935*len(program)-612*k+33, 2))
    change = None if flip is None else (2647*flip+117, -935*flip-3)
    engine, values = sample(data, windows, backend, flip=change)
    raw = tuple((t, j, word) for (t, j, _), word in zip(windows, values, strict=True))
    states = []
    for k, op in enumerate(program):
        state = 3-int(values[2*k], 2)
        if state != i or values[2*k+1] != f"{1-(i&1)}{i>>1}":
            raise AssertionError(("raw cells", k, state, i))
        states.append(state)
        if k == flip:
            i ^= i >> 1
        i = wheel.transition(i, op)
    held = tuple(3-int(word, 2) for word in values[2*len(program):])
    if held != (i,)*(returns+1):
        raise AssertionError(("held output", held, i))
    return Report(engine, (*states, held[0]), held, raw)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("state", type=int)
    parser.add_argument("program")
    parser.add_argument("--returns", type=int, default=2)
    parser.add_argument("--flip", type=int, help="complement one raw cell in this zero-based slot")
    args = parser.parse_args()
    print(replay(args.state, args.program, args.returns, flip=args.flip))
