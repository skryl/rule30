"""The short 10 mark on the (0,01) Drift grid."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift.compass_queue_flare_drift import bit, LEFT, RIGHT
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def slots(word):
    w = binary(word)
    return "0"*(5*max(0, len(w)//2-1)+3)+"".join(
        ("10" if b == "0" else "00") for b in w[1::2])


def install(word):
    requests = slots(word)
    data = [bit(38+597+i) for i in range(429*len(requests)+2)]
    for i, b in enumerate(requests):
        data[429*i] = str(1-int(b))
    return Row("".join(data), 597, LEFT, RIGHT)


def date(j):
    return 1194+858*j


def parse(word):
    if not word or len(word) % 2:
        raise ValueError("use pairs 01 with at most one 10")
    parts = [word[i:i+2] for i in range(0, len(word), 2)]
    if set(parts)-{"01", "10"} or parts.count("10") > 1:
        raise ValueError("use pairs 01 with at most one 10")
    return len(parts)-1


@dataclass(frozen=True)
class Grid:
    empty: int | None
    first: int | None
    generated: str
    through: int


def replay(word, backend="auto"):
    m = parse(word)
    bound = 7*m+3
    row = install(word)
    end = date(bound)+11
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(date(j), 2+429*q, 5)
                for j in range(bound+1) for q in range(bound+1)]
    windows.sort()
    _, raw = sample(row, windows, backend)
    cells = dict(zip(windows, raw, strict=True))
    column = "".join(cells[t, 2, 1] for t in range(end+1))
    alarm = first_end(column, "00")
    if column[:alarm] != (BEAT*(end//11+1))[:end+1][:alarm]:
        raise AssertionError("early change in the site-2 oscillator")

    # Independent source replay only after sampling the ordinary orbit.
    history = [word]
    for j in range(bound):
        tape = history[-1]
        if not tape:
            break
        history.append(tape[1:]+(("0", "01")[j % 2] if tape[0] == "1" else ""))
    empty = None if history[-1] else len(history)-1
    if alarm != (None if empty is None else date(empty)):
        raise AssertionError("first date")
    for j in range(len(history)):
        q = next((q for q in range(bound+1) if cells[date(j), 2+429*q, 5][0] == "0"), None)
        if q != (None if empty is None else empty-j):
            raise AssertionError((j, q, empty))
        if q is not None and cells[date(j), 2+429*q, 5][-1] != str(j % 2):
            raise AssertionError("wrong phase")
    return Grid(empty, alarm, history[len(word)], end)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, args.backend))
