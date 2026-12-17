"""Replay a four-slot moving Rule 30 FIFO and its stationary equality alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four.hidden_tile_holly_four import west, words
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD, load
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ENCODE = (14, 15, 12, 1, 10, 11, 0, 5, 6, 7, 4, 9, 2, 3, 8, 13)
KEYS = {
    "0": {0: 96070, 18: 188823},
    "N": {5: 327498, 21: 377524},
    "C": {2: 96070, 19: 435930},
    "1": {0: 96070, 17: 336156},
}


def commands(op):
    return tuple(KEYS[op].get(j, 431285) for j in range(50))


def advance(bits, op):
    b = {"0": "0", "N": str(1-int(bits[-1])), "C": bits[-1], "1": "1"}[op]
    return bits[1:]+b


@lru_cache(maxsize=48)
def controller(program, target, turns, backend):
    phase = ENCODE[int(target, 2)]
    suffix = west(0, words()[1][phase], turns, backend)
    if not program:
        return suffix
    return load(tuple(q for op in program for q in commands(op)), suffix, backend)


@dataclass(frozen=True)
class Result:
    backend: str
    states: tuple
    starts: tuple


def replay(bits, program, target, *, turns=1, backend="auto", right="0"):
    if len(bits) != 4 or len(target) != 4 or set(bits+target) - set("01"):
        raise ValueError("the initial word and the target must each be four binary digits")
    if set(program) - set(KEYS) or not 0 <= turns:
        raise ValueError("expected operations 0, 1, N or C and a nonnegative clock duration")
    n = len(program)
    duration = 650*n+273
    origin = 300*n+126
    y = controller(program, target, turns, backend)
    row = Row(y+words()[0][ENCODE[int(bits, 2)]], origin-len(y), right=right)
    points = []
    for k in range(n+1):
        x = origin-300*k
        points.extend([(650*k, x, 13), (650*k+5, x+22, 1)])
    points.append((duration, 0, 11))
    for k in range(turns):
        base = duration+PERIOD*k
        points.extend([(base+ANCHOR, START, len(SPATIAL)), (base+PERIOD, 0, 11)])
    if turns:
        points.extend((t, SENSOR, 1) for t in range(duration+turns*PERIOD))
        points.sort(key=lambda a: a[0])
    actual, data = sample(row, points, backend)
    column = "".join(w for (_, x, _), w in zip(points, data) if x == SENSOR)
    reads = [w for (_, x, _), w in zip(points, data) if x != SENSOR]
    states = []
    for k in range(n+1):
        tail, head = reads[2*k:2*k+2]
        observed = str(1-int(head))+tail[11]+tail[9]+str(1-int(tail[0]))
        if observed != bits:
            raise AssertionError(("FIFO", k, bits, observed))
        if k >= 4 and states[k-3][-1] != observed[0]:
            raise AssertionError(("lost write", k))
        states.append(observed)
        if k < n:
            bits = advance(bits, program[k])
    match = bits == target
    outputs = reads[2*(n+1):]
    if not all(w.startswith(packet(4 if match else 7)) for w in outputs[::2]):
        raise AssertionError("bad discharge packet")
    if any((w == SPATIAL) != match for w in outputs[1::2]):
        raise AssertionError("bad spatial detector")
    starts = tuple(positions(column, VERTICAL))
    expected = tuple(duration+PERIOD*k+ANCHOR for k in range(turns) if match)
    if tuple(t for t in starts if n <= 25 or t >= duration) != expected:
        raise AssertionError(("vertical detector", starts, expected))
    for k in range(turns):
        if column[duration+PERIOD*k+MARK] != str(int(not match)):
            raise AssertionError(("missing high", k))
    return Result(actual, tuple(states), starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="four binary digits, oldest first")
    parser.add_argument("program", help="0, 1, C to copy the newest or N to invert it")
    parser.add_argument("target", help="alarm on this exact final word")
    parser.add_argument("--turns", type=int, default=1)
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
    except ValueError as e:
        parser.error(str(e))
    print(result.backend, "oldest first")
    print("   tick  origin  slots  action")
    for k, bits in enumerate(result.states):
        action = args.program[k] if k < len(args.program) else "compare"
        print(f"{k*650:7d}  {300*(len(args.program)-k)+126:6d}   {bits}  {action}")
    print("alarm starts", result.starts)


if __name__ == "__main__":
    main()
