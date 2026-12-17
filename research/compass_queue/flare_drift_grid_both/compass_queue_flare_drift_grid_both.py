"""Two literal pins per input pair on the Drift grid for (0, 01)."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift.compass_queue_flare_drift import bit, LEFT, RIGHT, RULES
from research.compass_queue.flare_drift_grid.compass_queue_flare_drift_grid import date
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def install(word):
    """Copy each bit once. The layout uses only the number of pairs."""
    if not binary(word) or len(word) % 2:
        raise ValueError("use one or more complete pairs")
    m = len(word)//2 - 1
    data = [bit(38+597+i) for i in range(429*(7*m+7)+2)]
    for i, (a, b) in enumerate(zip(word[::2], word[1::2], strict=True)):
        data[429*(5*m+3+2*i)] = b
        data[429*(5*m+6+2*i)] = str(1-int(a))
    return Row("".join(data), 597, LEFT, RIGHT)


def spin(k, suffix):
    return "1"*(k % 2)+"01"*(k//2)+suffix


def turn(m, mark, k):
    return k % 2, spin(k, mark+"01"*(m-(k+1)//2))


def state(m, q, long):
    """Expand the quotient state in one row, as in Grid.short and Scan.state."""
    d = int(long)
    if q <= m+d:
        return (m+1-d+q) % 2, "0"*q
    if q <= 3*m+d:
        k = q-(m+d)
        return (k+1) % 2, spin(k, "0"*(m+d-(k+1)//2))
    if long and q == 3*m+2:
        return 0, "1"+"01"*m
    if long and q == 3*m+3:
        return 1, "01"+"01"*m
    if q <= 5*m+1+3*d:
        return turn(m, "001" if long else "0", q-(3*m+1+3*d))
    if q == 5*m+2+3*d:
        return 1, str(d)+"01"*m+"0"
    return turn(m, "1"+str(d), q-(5*m+3+3*d))


def display(m, high, grid):
    """One phase site and five-site windows in order, with no history."""
    if high == "0":
        return (1, "1"+"01"*m), 859
    for q, sites in enumerate(grid):
        if sites[0] == "0":
            long = (q+int(sites[4])) % 2 == m % 2
            return state(m, q, long), 858
    return (0, "01"*(m+1)), 857


@dataclass(frozen=True)
class Report:
    empty: int | None
    first: int | None
    generated: str
    through: int
    commands: tuple


def replay(word, backend="auto"):
    row = install(word)
    if any(word[i:i+2] == "00" for i in range(0, len(word), 2)) or word[::2].count("1") > 1:
        raise ValueError("replace at most one 01 by 10 or 11")
    m = len(word)//2 - 1
    bound = 7*m+6
    end = date(bound)+11
    ticks = {date(j)-r for j in range(bound+1) for r in (0, j % 2)}
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(t, 0, 1) for t in ticks]
    windows += [(t, 2+429*q, 5) for t in ticks for q in range(bound+1)]
    windows.sort()
    _, raw = sample(row, windows, backend)
    cells = dict(zip(windows, raw, strict=True))
    column = "".join(cells[t, 2, 1] for t in range(end+1))
    alarm = first_end(column, "00")
    if column[:alarm] != (BEAT*(end//11+1))[:end+1][:alarm]:
        raise AssertionError("early change in the site-2 oscillator")

    commands = []
    t = 1194
    for _ in range(bound+1):
        grid = (cells[t, 2+429*q, 5] for q in range(bound+1))
        (phase, tape), delay = display(m, cells[t, 0, 1], grid)
        commands.append((t, phase, tape))
        if not tape:
            break
        t += delay

    # Independent source comparison after sampling and decoding.
    tape = word
    empty = None
    for j, (t, phase, visible) in enumerate(commands):
        if (phase, visible) != (j % 2, tape):
            raise AssertionError((j, t, phase, visible, tape))
        if not tape:
            empty = j
            break
        tape = tape[1:]+(RULES[j % 2] if tape[0] == "1" else "")
    if alarm != (None if empty is None else date(empty)):
        raise AssertionError((empty, alarm))
    return Report(empty, alarm, commands[len(word)][2], end, tuple(commands))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    result = replay(args.word, args.backend)
    for j, (t, phase, tape) in enumerate(result.commands):
        print(f"{j:4d} {t:8d} {phase} {tape or 'empty'}")
    print(f"First 00 at site 2 = {result.first} through tick {result.through}")
