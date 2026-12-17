"""An always-rearming receiver with arbitrary eastern input.

One literal detector is checked at every tick. The independent packed
eastern projection and the state table only verify ordinary evolution.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.compass_queue.overview.compass_queue import evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head.sentry.watch_head_sentry import tick
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE, patch

ACTIVE = 0xEFEEE
IDLE = 958 * 1025
ALARM = f"{1876:011b}"[::-1]
PROGRAM = Program(("1", "0"))
HEAD = int(("1"+header(PROGRAM)+"1")[::-1], 2)
WRITE = (196, 212)
SPACER = 43
ROUNDS = 50


@cache
def wall(rounds):
    """Return western sites in order of increasing site, ending at 0."""
    if rounds is not None:
        if rounds < 0:
            raise ValueError("negative round count")
        bits = patch((3, 3, 7, 3)*rounds)
        return "".join(map(str, bits[::-1]))
    a, b = ACTIVE, 0
    bits = []
    for _ in range(1524):
        bits.append(str(a & 1))
        a, b = ((a >> 1) | ((a & 1) << 19)) ^ (a | b), a
    if (a, b) != (IDLE, 640 * 1025):
        raise AssertionError("western splice")
    return "".join(reversed(bits))


def install(z, rounds=None):
    if z < 0:
        raise ValueError("negative suffix")
    lower = wall(rounds)
    data = f"{164+512*z:b}"[::-1]
    return Row(lower+data, 1-len(lower), LEFT)


def charge(word):
    if word not in ("", "0", "1"):
        raise ValueError("expected blank or a single letter")
    return SPACER + (evolve(HEAD << 10, 1+4*launch(0, word)) << 6)


@cache
def states(active):
    column = ACTIVE if active else IDLE
    possible = STABLE
    out = []
    for phase in range(20):
        c = column >> phase & 1
        out.append(possible)
        for x in possible:
            if not c and x & 1:
                raise AssertionError("western clock")
            expected = bool(active and phase == 16 and x & 256)
            if ((not c and x % 1024 == 938) != expected):
                raise AssertionError("unqualified sample")
        possible = frozenset(tick(x | (b << 13), c) % 8192
                             for x in possible for b in (0, 1))
    if not possible <= STABLE or (active and any(x % 512 != 164 for x in possible)):
        raise AssertionError("return")
    return tuple(out)


@dataclass(frozen=True)
class Record:
    rounds: int | None
    ticks: int
    alarms: tuple[int, ...]
    rejected_highs: int


def check(z, rounds=None, ticks=1600, edit=None, backend="auto"):
    if ticks < 0 or (edit and (edit[0] < 0 or edit[1] <= 13)):
        raise ValueError("need a nonnegative time and an edit above site 13")
    row = install(z, rounds)
    windows = [(t, 0, 14) for t in range(ticks+1)]
    mode, seen = sample(row, windows, backend, flip=edit)
    x = 164 + 512*z
    alarms, high = [], 0
    for t, sites in enumerate(seen):
        j, phase = divmod(t, 20)
        active = rounds is None or j < rounds
        c = (ACTIVE if active else IDLE) >> phase & 1
        if (x % 8192 not in states(active)[phase] or
                int(sites[::-1], 2) != c+2*(x % 8192)):
            raise AssertionError(("prefix", t))
        event = sites[:11] == ALARM
        if event != (active and phase == 16 and sites[9] == "1"):
            raise AssertionError(("detector", t))
        if event:
            alarms.append(t)
        elif sites[9] == "1":
            high += 1
        if edit and t == edit[0]:
            x ^= 1 << (edit[1]-1)
        x = tick(x, c)
    return mode, Record(rounds, ticks, tuple(alarms), high)


def replay(word, rounds=ROUNDS, edited=False, backend="auto"):
    z = charge(word)
    if edited and word != "1":
        raise ValueError("no generated one")
    if word == "1":
        upper = z >> 6
        if (evolve(upper, 64) != upper ^ 1 or
                evolve(upper, 196) != evolve(HEAD << 10, 1+4*launch(3, "1"))):
            raise AssertionError("wrong moving register")
        _, sites = sample(install(z, rounds), [(196, 212, 16)], backend)
        if sites[0][0] != "0" or int(sites[0][::-1], 2) != evolve(upper, 196):
            raise AssertionError("wrong generated data")
    return check(z, rounds, edit=WRITE if edited else None, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for n in (None, ROUNDS):
        for w in ("", "0", "1"):
            print(w or "blank", *replay(w, n, backend=args.backend))
        if args.diagnostic:
            print("edit", *replay("1", n, True, args.backend))
