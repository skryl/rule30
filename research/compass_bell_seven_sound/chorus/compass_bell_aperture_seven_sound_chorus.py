"""Siren on Queue. Check the 13-tick local receiver and compare launch ages.

The source replay uses command indices. Full Queue orbits at these ages
are impractically large. The 30-site cone replay is ordinary Rule 30.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_queue.overview.compass_queue import body, launch
from research.compass.siren.compass_siren import FLAG, encode, trace
from research.general.rule30.rule30 import Program

STOCK = 0x0F4B964B
TARGET = (FLAG*3)[1:]
SHORT = TARGET[:-1]
CYCLE = NORMAL[12:] + NORMAL[:12]


def panels(x):
    """East is high. Initial strip starts at q−29, panel starts at q−16."""
    if not 0 <= x < 1 << 30:
        raise ValueError("expected one 30-site strip")
    out = []
    for t in range(14):
        out.append((x >> (13-t)) & 15)
        x ^= (x >> 1) | (x >> 2)
    return tuple(out)


def compatible(z):
    """Check the eastern update necessary for the specified panel trace.

    z holds the 13 sites strictly east of the panel, including the tap.
    The western exterior can be arbitrary. All panel bits used below are
    observations, independent of the western preparation.
    """
    if not 0 <= z < 1 << 13:
        raise ValueError("expected thirteen eastern sites")
    for panel, after in zip(CYCLE, CYCLE[1:] + (BREAK,)):
        a, b = (panel >> 2) & 1, panel >> 3
        if a ^ (b | (z & 1)) != after >> 3:
            return False
        z = ((z << 1) | b) ^ (z | (z >> 1))
    return True


def guard(z):
    return z & 0xB32 == 0x320


class Appointment(NamedTuple):
    command: int
    head: int
    short_age: int
    real_age: int
    train: bool


def appointments(p, word, steps):
    """Compare rank ages for the real and off-route launches."""
    for state in trace(p, word, steps):
        j = state.pop
        if j % 12 != 1 or not state.tape:
            continue
        if (j + len(state.tape)) % 4:
            raise AssertionError("impossible live tape length")
        a = launch(3*j, SHORT)
        b = launch(3*j, state.tape)
        train = state.tape.startswith(TARGET)
        if train:
            extra = state.tape[len(TARGET):]
            if b-a != (1+2*body(extra)) << (3*j+32):
                raise AssertionError("wrong period for moving cone")
        yield Appointment(j, int(state.tape[0]), a, b, train)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="1")
    parser.add_argument("--steps", type=int, default=120)
    args = parser.parse_args()
    for bit in range(2):
        cells = panels(STOCK | (bit << 29))
        print(f"tap {bit}", *(f"{x:04b}"[::-1] for x in cells))
    p = Target(Program(("1",)), 0)
    print("initial age", launch(0, encode(args.word)))
    for event in appointments(p, args.word, args.steps):
        print(event)


if __name__ == "__main__":
    main()
