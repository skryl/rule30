"""Three independent Queue taps, including a nonempty unmarked append.

The local phase classifier dispatches before the last head visit.
Changing the same ray early or at that later visit has different effects.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, lay, verify_safe

INPUTS = tuple(f"{i:03b}" for i in range(8))
PREFIX = 0x62160B51329C
ROOF = 0x39D739AC6
SEED = 0x39D728F69


def install(n, word):
    if word not in INPUTS:
        raise ValueError("expected exactly three bits")
    a, b, c = map(int, word)
    z = ROOF | a << 14 | b << 5 | c
    return lay(n, PREFIX | z << 47)


def program(length):
    if length < 1:
        raise ValueError("expected positive unmarked appendant length")
    return Program(("1"+"0"*length, "0"*length))


def separation(length):
    return 130*body(program(length).rules[1])


def command_window(length, word):
    """First enabled phase-zero command interval, independent of Rule 30 replay."""
    p = program(length)
    if word not in INPUTS:
        raise ValueError("expected exactly three bits")
    start = launch(0, word)
    states = list(p.states(word, 3))
    for j, (phase, tape) in enumerate(states[:3]):
        if phase == 0 and tape.startswith("1"):
            return (32*(launch(3*j, tape)-start),
                    32*(launch(3*(j+1), states[j+1][1])-start))
    if any("1" in w for _, w in states[2:]):
        raise AssertionError("unaccounted candidate")
    return None


@dataclass(frozen=True)
class Triple:
    word: str
    interval: tuple[int, int] | None
    intervention: int | None
    original: int | None
    first: int | None


def replay(word, intervention=None, backend="auto"):
    """Exact orbit for the shortest table. Times beyond it grow exponentially."""
    n = separation(1)
    p = 41*n
    row = install(n, word)
    interval = command_window(1, word)
    a, b, c = map(int, word)
    deadline = 180+129*n
    if interval and not interval[0] < deadline < interval[1]:
        raise AssertionError("alarm outside command")
    expected = bool(a or c)
    flip = None
    if intervention is not None:
        if a or not b or intervention not in (8, 75, 65888):
            raise ValueError("use tick 8, 75 or 65888 on 010 or 011")
        flip = intervention, p+48+intervention
        if intervention == 8:
            expected = not expected
    windows = {(t, 0, 2) for t in range(deadline+1)}
    windows.update(((0, p+48, 1), (0, p+53, 1), (0, p+62, 1)))
    if flip:
        windows.add((*flip, 1))
    if not a and intervention is None:
        windows.add((96, p+149, 1))
        last = 65888 if b else 864
        windows.add((last, p+48+last, 1))
    if expected:
        windows.add((180, p, 17))
    else:
        windows.add((182, p+1, 11))
    windows = sorted(windows)
    name, data = sample(row, windows, backend, flip=flip)
    values = dict(zip(windows, data, strict=True))
    if "".join(values[0, p+i, 1] for i in (62, 53, 48)) != word:
        raise AssertionError("incorrect data cells")
    if not a and intervention is None:
        if int(values[96, p+149, 1]) != 1-b or int(values[last, p+48+last, 1]) != 1-c:
            raise AssertionError("wrong later tap")
    if expected:
        if int(values[180, p, 17][::-1], 2) != PACKET << 1:
            raise AssertionError("missing packet")
    elif int(values[182, p+1, 11][::-1], 2) not in SAFE:
        raise AssertionError("missing lock")
    first = next((t for t in range(deadline+1) if values[t, 0, 2] == "01"), None)
    if first != (deadline if expected else None):
        raise AssertionError("unexpected detector result")
    original = int(values[flip+(1,)]) if flip else None
    return name, Triple(word, interval, intervention, original, first)


def verify_taps(word):
    z = int(install(0, word).data[47:][::-1], 2)
    if z != evolve(SEED, 32*launch(0, word)) or evolve(z, 31) >> 33 != 1:
        raise AssertionError("incorrect clock or table")
    for exponent, index in ((1, 14), (4, 5), (7, 0)):
        if (z ^ evolve(z, 32 << exponent)).bit_length() != index+1:
            raise AssertionError(("wrong tap", exponent))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    verify_safe()
    for w in INPUTS:
        verify_taps(w)
        print(*replay(w, None, args.backend))
        if args.diagnostic and w in ("010", "011"):
            for tick in (8, 75, 65888):
                print(*replay(w, tick, args.backend))
