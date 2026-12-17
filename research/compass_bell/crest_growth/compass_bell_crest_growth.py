"""Two stationary detectors for the growth family (1, 1, 01(101)^q)."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary, words


def table(q):
    if not isinstance(q, int) or q < 0:
        raise ValueError("expected a nonnegative integer growth rate")
    return Program(("1", "1", "01"+"101"*q))


def expand(q, w):
    table(q)
    full = len(binary(w))//3
    return ("".join(w[j:j+3]+(w[j+2]+"0"+w[j+2])*q for j in range(0, 3*full, 3))
            + w[3*full:])


def board(q, w):
    return ribbon.board(expand(q, w))


def time(q, w, j):
    k, r = divmod(j, 3)
    return 286*(k+min(k, len(w)//3)*q)+11*r


@dataclass(frozen=True)
class Result:
    backend: str
    rate: int
    tape: str
    patch: int
    command: int | None
    sign: int | None
    alarm: int | None
    max_tape: int
    through: int


def replay(q, w, backend="auto"):
    """Evolve the physical cone first. Then check the growing queue directly."""
    x = board(q, w)
    offset = len(w)//3*q
    k = len(w)+2*offset+1
    through = time(q, w, 3*k+1)+29
    mode, rows = sample(x, [(t, -2, 20) for t in range(through+1)], backend)
    sign = next((t for t, r in enumerate(rows) if r[15:] == "11101"), None)
    alarm = next((t for t, r in enumerate(rows) if r[:4] == "0011"), None)

    first, peak = None, len(w)
    for j, (phase, rem) in enumerate(table(q).states(w, 3*k+1)):
        peak = max(peak, len(rem))
        t = time(q, w, j)
        mark = phase == 1 and rem.startswith("1")
        if (rows[t][15:] == "11101") != mark:
            raise AssertionError(("instantaneous comparison", q, w, j))
        if phase == 1 and rows[t][15:] != "1110"+(rem[:1] or "0"):
            raise AssertionError(("pin", q, w, j))
        if mark:
            first = j
            break
    if sign != (None if first is None else time(q, w, first)):
        raise AssertionError(("first trigger", q, w, sign, first))
    if alarm != (None if sign is None else sign+29):
        raise AssertionError(("lower alarm", q, w, alarm, first))
    return Result(mode, q, w, len(x.data), first, sign, alarm, peak, through)


def verify(bound, rate, backend="auto"):
    cases = marks = peak = 0
    for w in words(bound):
        r = replay(rate, w, backend)
        cases += 1
        marks += r.command is not None
        peak = max(peak, r.max_tape)
    return cases, marks, peak


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="101101001")
    parser.add_argument("--rate", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", type=int, metavar="N", help="all tapes through length N")
    args = parser.parse_args()
    if args.all is None:
        print(replay(args.rate, args.tape, args.backend))
    else:
        n, hits, max_tape = verify(args.all, args.rate, args.backend)
        print(args.rate, "rate", n, "orbits", hits, "marks", max_tape, "peak tape")
