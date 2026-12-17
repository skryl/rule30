"""Read and reverse the final generated singleton of the (0,01) program."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift.compass_queue_flare_drift import RULES, bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def source(n, ab):
    if len(binary(ab)) != 2:
        raise ValueError("use two bits")
    return "1"+ab[0]+"1110"+"01"*(2*natural(n))+ab[1]+"11111"


def last(n):
    return 39+10*n


def contact(k):
    return 35+572*k


def install(word):
    """Width chooses the position. Two separate letters choose the data."""
    if len(binary(word)) < 12 or len(word) % 4:
        raise ValueError("expected width 12+4n")
    n = (len(word)-12)//4
    data = "".join(str(1-int(b)) for b in (word[1], word[-6]))+"1"
    return Row(data, 24+286*last(n), "".join(bit(61-j) for j in range(143)),
               "".join(bit(65+j) for j in range(143)))


def step(tape, phase):
    return tape[1:]+(RULES[phase] if tape[0] == "1" else "")


def read(column, t):
    if column[t] == "1":
        return "01", 5
    if column[t-1] == "1":
        return "1", 6
    return "", 0


@dataclass(frozen=True)
class Report:
    word: str
    generated: str
    before: str
    after: str
    tick: int
    empty: int | None
    first: int | None
    tail: tuple


def replay(n, ab, *, flip=False, extra=12, backend="auto"):
    word = source(n, ab)
    row = install(word)
    k = last(n)
    t = contact(k)
    stop = t+15+11*(natural(extra)+1)
    windows = [(u, 2, 1) for u in range(stop+1)]
    windows.extend((contact(j), 10, 1) for j in range(k+1))
    windows.sort()
    _, raw = sample(row, windows, backend, flip=(t, 10) if flip else None)
    cells = dict(zip(windows, raw, strict=True))
    column = "".join(cells[u, 2, 1] for u in range(stop+1))
    alarm = first_end(column, "00")
    if column[:alarm] != (BEAT*(stop//11+1))[:stop+1][:alarm]:
        raise AssertionError("clock changed before the first report")
    if any(cells[contact(j), 10, 1] != "1" for j in range(k)):
        raise AssertionError("early low at site 10")
    before = cells[t, 10, 1]
    after = str(int(before) ^ int(flip))
    commands = [(t, after)]
    u = t+15
    while u <= stop:
        visible, delay = read(column, u)
        commands.append((u, visible))
        if not delay:
            break
        u += delay

    # Independently pop/append the entire original prefix, including
    # all regenerated words. The optional intervention happens only at k.
    tape = word
    for j in range(k):
        if not tape:
            raise AssertionError(("early empty", j))
        tape = step(tape, j % 2)
        if j+1 == len(word):
            generated = tape
    if tape != before:
        raise AssertionError(("last head", tape, before))
    tape = after
    empty = None
    for d, (tick, seen) in enumerate(commands):
        if seen != tape:
            raise AssertionError((k+d, tick, tape, seen))
        if not tape:
            empty = k+d
            break
        tape = step(tape, (k+d) % 2)
    expected = None if after == "1" else t+15
    if alarm != expected or empty != (None if after == "1" else k+1):
        raise AssertionError((alarm, expected, empty))
    return Report(word, generated, before, after, t, empty, alarm, tuple(commands))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("bits")
    cli.add_argument("--flip", action="store_true")
    cli.add_argument("--extra", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    v = replay(args.n, args.bits, flip=args.flip, extra=args.extra, backend=args.backend)
    print(f"{v.word} -> first generated queue {v.generated}")
    print(f"Site 10 at {v.tick} = {v.before}, using {v.after}")
    for j, (tick, tape) in enumerate(v.tail, last(args.n)):
        print(f"{j:4d} {tick:8d} {tape or 'empty'}")
    print(f"First 00 at site 2 = {v.first}")
