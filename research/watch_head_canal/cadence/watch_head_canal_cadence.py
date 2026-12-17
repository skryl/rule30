"""Check the fixed seven-phase example on literal triples and any ring count.

The Rule 30 replay ends after the local decision. The arrival calculation
uses the proved 129-tick per station law, not an astronomical full replay.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, verify_safe
from research.watch_head_canal.triple.watch_head_canal_triple import INPUTS, install, verify_taps

RING = "0010000"
PROGRAM = Program(("10", RING, "1", "", "", "", "0"*17))


@dataclass(frozen=True)
class Cadence:
    word: str
    rings: int
    writes: int
    turn: int | None
    interval: tuple[int, int] | None
    first: int | None


def separation(k):
    if k < 0:
        raise ValueError("negative ring count")
    return 13 << (63+42*k)


def check_local(word):
    verify_taps(word)
    x = install(0, word)
    z = int(x.data[47:][::-1], 2)
    if evolve(z, 31) >> 24 != int("".join(PROGRAM.rules)[::-1], 2):
        raise AssertionError("incorrect raw header")
    _, data = sample(x, [(t, 0, 2) for t in range(181)] +
                     [(180, 0, 17), (182, 1, 11)], "python")
    first = next((t for t, value in enumerate(data[:-2]) if value == "01"), None)
    if "1" in word[::2]:
        if first != 180 or int(data[-2][::-1], 2) != 2*PACKET:
            raise AssertionError("positive local decision")
    elif first is not None or int(data[-1][::-1], 2) not in SAFE:
        raise AssertionError("negative lock")


def check(k, word):
    if word not in INPUTS:
        raise ValueError("expected three bits")
    n = separation(k)
    w = word+"000"+RING*k
    a, b, c = map(int, word)
    extra = int(bool(b and not a))
    turn = len(w)+7*extra
    states = list(PROGRAM.states(w, turn+1))
    writes = sum(bool(s.startswith("1") and PROGRAM.rules[p]) for p, s in states[:turn])
    if writes != a+b+c+k+extra:
        raise AssertionError("wrong count of nonempty writes")
    if any(p == 6 and s.startswith("1") for p, s in states[:turn]):
        raise AssertionError("earlier mark")
    if not a and not c:
        loop = (6, RING*(k+b))
        if states[len(w)] != loop:
            raise AssertionError("incorrect negative ring")
        if k+b and list(PROGRAM.states(w, len(w)+7))[-1] != loop:
            raise AssertionError("negative ring lost")
        return Cadence(word, k, writes, None, None, None)
    phase, at = states[turn]
    if phase != 6 or not at.startswith("1"):
        raise AssertionError("missing first marked command")
    t = 32*(launch(3*turn, at)-launch(0, w))
    end = 32*(launch(3*(turn+1), states[turn+1][1])-launch(0, w))
    first = 180+129*n
    if not 180 < t < first < end:
        raise AssertionError("incorrect deadline")
    return Cadence(word, k, writes, turn, (t, end), first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rings", type=int, nargs="?", default=1)
    args = parser.parse_args()
    verify_safe()
    for w in INPUTS:
        check_local(w)
        print(check(args.rings, w))
