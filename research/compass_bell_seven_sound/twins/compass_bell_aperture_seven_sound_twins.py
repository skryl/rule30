"""Twins, a repeated phase comparison ending in real tag exhaustion.

The Rule 30 rows are enormous. Replay the tag and Pilot installer
independently, then give the exact two possible physical time scales.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.pilot.compass_bell_aperture_seven_sound_pilot import plan
from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program

U = "100000"
D = "001000"
E = "000010"
PROGRAM = Program(("", "", D, "", "0", "", U, "", D, "", E, ""))


def tape(a, b):
    if min(a, b) < 0:
        raise ValueError("negative input")
    return U*a+D+U*b+E


@dataclass(frozen=True)
class Generation:
    steps: int
    phase: int
    word: str
    writes: int


def rows(word, depth):
    phase = steps = 0
    for _ in range(depth):
        states = list(PROGRAM.states(word, len(word), phase))
        writes = sum(int(v[0] == "1" and bool(PROGRAM.rules[p])) for p, v in states[:-1])
        yield Generation(steps, phase, word, writes)
        steps += len(word)
        phase, word = states[-1]
    yield Generation(steps, phase, word, 0)


def compare(a, b, digits=None):
    w = tape(a, b)
    if digits is None:
        digits = (len(w)//6).bit_length()
    if digits < 0:
        raise ValueError("negative digit count")
    depth = digits+2
    k, age = plan(PROGRAM, w, depth)
    history = list(rows(w, depth))
    last = history[-1]
    if (last.steps != k or launch(0, w)+age != launch(3*k, last.word)
            or (last.word == "") != (a % (1 << digits) != b % (1 << digits))):
        raise AssertionError("meter or decision")
    for i, row in enumerate(history[:-1]):
        left, right = a >> i, b >> i
        if row.phase != 0 or row.word != tape(left, right):
            raise AssertionError("incorrect halving")
        if (left ^ right) & 1:
            for j, q in enumerate(history[i+1:i+4]):
                if j == 0 and (q.phase != 6 or not q.word.endswith(D+"0")
                               and not q.word.endswith(U+"0")):
                    raise AssertionError("missing phase shift")
                if j == 1 and (q.phase % 2 == 0 or D not in q.word or q.writes):
                    raise AssertionError("active odd pass")
                if j == 2 and q.word:
                    raise AssertionError("should have exhausted")
            break
    return age, history


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--digits", type=int, help="budget d+2 generations")
    opt = parser.parse_args()
    age, history = compare(opt.m, opt.n, opt.digits)
    print("generation   commands   phase   tape length   writes in next pass")
    for i, r in enumerate(history):
        print(f"{i:10} {r.steps:10} {r.phase:7} {len(r.word):13}",
              r.writes if i+1 < len(history) else "-")
    print("strobe age bit length", age.bit_length())
    if history[-1].word:
        print("stationary clock survives")
    else:
        # This calculation never evaluates the reference turn.
        for a in (1, 3):
            t = a*age << 25
            print("multiplier", a, "would give loss tick bit length",
                  (t+55+129*(t+5)+1).bit_length())


if __name__ == "__main__":
    main()
