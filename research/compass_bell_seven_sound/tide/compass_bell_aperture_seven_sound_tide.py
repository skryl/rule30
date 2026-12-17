"""Raw Tide table, command phase and local 13-tick receiver checks.

The source replay is a literal pop-by-pop simulation. Queue ages are
symbolic. Complete Rule 30 simulations at those ages are infeasible.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell_seven_sound.chorus.compass_bell_aperture_seven_sound_chorus import FLAG, STOCK, panels
from research.compass_queue.overview.compass_queue import body, launch
from research.general.rule30.rule30 import Program, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK

CREST = FLAG*3 + "0001100110011" + "0"*35
CUT = CREST[1:52]


def serial(word):
    return "".join("0"*47 + b+"0"+b + "0"*10 for b in binary(word))


def source(p, word):
    rules = [""]*(60*p.size)
    for i, production in enumerate(p.program.rules):
        rules[60*i+1] = rules[60*i+2] = CREST
        rules[60*i+47] = CREST if p.mark == i else serial(production)
    rules[-1] = serial(word)
    return Program(tuple(rules)), "0"*(len(rules)-3)+"101"


def beat(t):
    return CLOCK >> ((1+t) % 13) & 1


def anomaly(t):
    return beat(t) ^ int(t == 13)


def mismatch(s):
    """On a quiet trial the auxiliary clock is prescribed from 14 to 65."""
    if not 1 <= s <= 52:
        raise ValueError("expected a window start in 1..52")
    return next(t for t in range(14) if s+t >= 14 and beat(s+t) != anomaly(t))


class Packet(NamedTuple):
    index: int
    command: int
    active: bool
    queue_age: int


def trace(p, word, count):
    q, initial = source(p, word)
    a = launch(0, initial)
    for j, (_, w) in enumerate(q.states(initial, 60*count)):
        if not w or j % 60 != 1:
            continue
        n = launch(3*j, w)
        if (n-a) % 13 != 3:
            raise AssertionError("wrong phase")
        hit = w.startswith("1")
        if not w.startswith(CREST[1:] if hit else "0"*46):
            raise AssertionError("unexpected packet")
        if hit:
            m = launch(3*j, CUT)
            delta = (1+2*body("0"*7 + w[59:])) << (3*j+155)
            if m % 13 != n % 13 or n-m != delta:
                raise AssertionError("mismatched counterfeit")
        yield Packet(j//60, j, hit, n)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="001")
    parser.add_argument("--packets", type=int, default=8)
    args = parser.parse_args()
    for high in range(2):
        phase = "break" if high else "quiet"
        ys = panels(STOCK | (high << 29))
        print(phase, *(f"{y:04b}"[::-1] for y in ys))
    for r in trace(Target(Program(("1",)), 0), args.word, args.packets):
        print("packet", r.index, "command", r.command,
              "active" if r.active else "ordinary", "age mod 13", r.queue_age % 13)


if __name__ == "__main__":
    main()
