"""Two independently marked blocks on the cyclic tag table (0, 01)."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift.compass_queue_flare_drift import RULES, bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def source(r, s, t, ab):
    if len(binary(ab)) != 2:
        raise ValueError("two control bits required")
    a, b = ab
    return ("01"*natural(r)+"1"+a+"01"*(2*natural(s))+
            ("0111" if b == "1" else "1001")+"01"*natural(t))


def install(r, s, t, word):
    if len(binary(word)) != 2*natural(r)+4*natural(s)+2*natural(t)+6:
        raise ValueError("wrong word length")
    x = 24+286*(9*r+10*s+7*t+16)
    data = "".join(str(1-int(word[j])) for j in (2*r+1, 2*r+4*s+3))+"1"
    return Row(data, x, "".join(bit(61-j) for j in range(143)),
               "".join(bit(65+j) for j in range(143)))


def uniform(word):
    if len(word) % 8 != 6:
        raise ValueError("expected length 8n+6")
    n = (len(word)-6)//8
    return install(n, n, n, word)


def stamp(j):
    return 50+572*j


@dataclass(frozen=True)
class Report:
    word: str
    contact: tuple
    empty: int | None
    first: int | None
    reversed: int | None
    through: int


def replay(r, s, t, ab, backend="auto"):
    word = source(r, s, t, ab)
    row = install(r, s, t, word)
    k = 9*r+10*s+7*t+16
    stop = stamp(k+2)
    pin = (15, row.start-4)
    windows = [(i, 2, 1) for i in range(stop+1)]
    windows += [(stamp(j), row.start+stamp(j), 2) for j in range(k+3)]
    windows.append((*pin, 1))
    windows.sort()
    alarms = []
    for flip in (None, pin):
        _, raw = sample(row, windows, backend, flip=flip)
        cells = dict(zip(windows, raw, strict=True))
        column = "".join(cells[i, 2, 1] for i in range(stop+1))
        first = first_end(column, "00")
        if column[:first] != (BEAT*(stop//11+1))[:stop+1][:first]:
            raise AssertionError("clock mismatch before report")
        alarms.append(first)
        if flip is None:
            gate = cells[(*pin, 1)]
            if gate != str(int(ab[0] == ab[1])):
                raise AssertionError("XNOR contact")
            for j in range(k+3):
                p, q = cells[stamp(j), row.start+stamp(j), 2]
                if p != gate or q == ab[1]:
                    raise AssertionError(("moving read", j, p, q))

    # Independent queue iteration through exhaustion or a proven cycle.
    tape = word
    visited = set()
    for j in range(2*k+10):
        if not tape or (tape, j % 2) in visited:
            break
        visited.add((tape, j % 2))
        tape = tape[1:]+(RULES[j % 2] if tape[0] == "1" else "")
    else:
        raise AssertionError("unresolved source")
    empty = None if tape else j
    if empty not in (None, k) or alarms != ([None, stamp(k)] if tape else [stamp(k), None]):
        raise AssertionError((empty, k, alarms))
    return Report(word, (*pin, int(gate)), empty, *alarms, stop)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("bits")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.n, args.n, args.n, args.bits, args.backend))
