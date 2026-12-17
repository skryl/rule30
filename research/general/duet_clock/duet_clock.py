"""Uniform four-state automata at one Rule 30 clock rate."""

import argparse
from functools import lru_cache

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.watch.duet.watch_duet import (WORDS, bits, compose, crossing, data, gates,
                        predicate)
from research.watch.program.watch_program import WALL
from research.watch.store.watch_store import _back


# Each command advances the same two physical sites by the same amount.
KEYS = {"S": "3102", "X": "1023", "F": "2302"}
PULSES = {"S": 772269325926367, "X": 976228571394015, "F": 1076414902552953}
DT, DX = 3040, 1056


def compiler():
    layer = {"0123": ""}
    for _ in range(8):
        following = {}
        for f, code in layer.items():
            for key, g in KEYS.items():
                following.setdefault(compose(f, g), code+key)
        layer = following
    if len(layer) != 256:
        raise RuntimeError("incomplete transition table")
    return layer


CODES = compiler()


def segments(maps):
    yield crossing(5)
    for f in maps:
        if f not in CODES:
            raise ValueError("four output digits in the range 0 through 3 required")
        for key in CODES[f]:
            yield crossing(4, bits(PULSES[key], 50))
            yield crossing(7)


def transition(value):
    """Two hex gate numbers, or four next-state digits."""
    if len(value) == 2:
        return gates(*(int(x, 16) for x in value))
    if value not in CODES:
        raise ValueError("enter two hex opcodes or four state digits")
    return value


@lru_cache(maxsize=12)
def controller(maps, margin):
    """Construct the shared left program. No initial state is used."""
    origin = 60+DX*len(maps)
    width = origin+margin+1
    rail = (WALL*((width+154)//155))[:width]
    for head, pulses in reversed(list(segments(maps))):
        rail = head+_back(rail[:width-len(head)], pulses)
    return rail[::-1].translate(bytes.maketrans(b"\0\1", b"01")).decode()


def seed(maps, initial=0, *, extra=0, margin=None, full=False):
    """Default is the exact cone needed for every sample, plus a display margin.

    With full=True return the complete patch and fixed period-155 left wall.
    """
    maps = tuple(maps)
    end = 150+DT*len(maps)
    if margin is None:
        margin = end+600
    limit = 93*end
    if full:
        margin = limit
    if margin < end:
        raise ValueError("left cone would be incomplete")
    right = f"{data(initial, extra):b}"[::-1]
    patch = controller(maps, margin)+right
    if full:
        # Site -limit already displays WALL[0]. The next outer cell has phase 1.
        return Row(patch, -margin, (WALL[1:]+WALL[:1]).translate(
            bytes.maketrans(b"\0\1", b"01")).decode())
    return Row(patch, -margin)

def recognize(word, zero="0203", one="1133", accept=8):
    """One fixed action per letter, then a state test. Default means contains 101."""
    if any(c not in "01" for c in word):
        raise ValueError("expected a binary word")
    return [transition((zero, one)[int(c)]) for c in word]+[predicate(accept)]


def replay(maps, initial=0, *, extra=0, backend="auto", flip=False):
    """Check every eight-key instruction against the physical 42-cell payload."""
    maps = tuple(maps)
    x = seed(maps, initial, extra=extra)
    k = len(maps)
    base = 60+DX*k
    windows = [(0, base+2, 24)]
    for j in range(k+1):
        windows.append((150+DT*j, DX*(k-j)+1, 42))
    name, (raw, *values) = orbits.sample(x, windows, backend,
                                         flip=(0, base+2) if flip else None)
    assert int(raw[0])+2*int(raw[-1]) == initial
    state = initial ^ int(flip)
    out = []
    for j, payload in enumerate(values):
        if j:
            state = int(maps[j-1][state])
        actual = int(payload[3])+2*int(payload[35])
        if int(payload[::-1], 2) != WORDS[state] or actual != state:
            raise RuntimeError(f"bad register on step {j}")
        out.append((150+DT*j, DX*(k-j)+4, DX*(k-j)+36, state))
    return name, out


def verify(backend="auto"):
    for f in CODES:
        for i in range(4):
            name, states = replay([f], i, backend=backend)
            assert states[-1][-1] == int(f[i])
    return name


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", nargs="*", help="gate pairs e.g. 86 3A, or tables e.g. 1302")
    parser.add_argument("--initial", type=int, choices=range(4), default=0)
    parser.add_argument("--word", help="test whether a binary word contains 101")
    parser.add_argument("--accept", type=lambda s: int(s, 0))
    parser.add_argument("--flip", action="store_true", help="change the first input cell after loading")
    parser.add_argument("--verify", action="store_true", help="all 256 tables on all four states")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.verify:
        print(f"verified all 1024 physical runs on {verify(args.backend)}")
    else:
        if args.word is not None:
            if args.tables or args.accept is not None or args.initial != 0:
                parser.error("--word supplies its own automaton, initial state and acceptance test")
            maps = recognize(args.word)
        else:
            maps = list(map(transition, args.tables))
            if args.accept is not None:
                maps.append(predicate(args.accept))
        name, out = replay(maps, args.initial, flip=args.flip, backend=args.backend)
        print(f"{name}   low    high   state   q r   table   keys")
        for (t, a, b, value), f in zip(out, [""]+maps):
            print(f"{t:6d} {a:6d} {b:6d} {value:6d}   {value&1} {value>>1}   {f}    {CODES.get(f, '')}")
