"""Replay two generations through the same writable Horn site."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_horn.cyclic_scan_horn import (ANCHOR, MARK, PERIOD, RULES, SENSOR, SPATIAL, START,
                              TICKS, VERTICAL, board, dates, positions, starts, tape, validate)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def steps(p, q):
    dates(p, q)
    return 9, 4*(3+p+q)+1


def choices(word):
    """a alone leaves both writes alone. auv assigns each independently."""
    if len(binary(word)) == 1:
        return word*3
    if len(word) != 3:
        raise ValueError("give one input bit a or three bits auv")
    return word


def model(p, q, word, through):
    """Unroll the actual source, changing only the indicated tail word."""
    a, u, v = choices(word)
    left, right = steps(p, q)
    data = tape(p, q, a+"1")
    heads = []
    for k in range(4*through+1):
        if k == left:
            front = "010"+"0010"*(p+q)
            validate(data, front+a+"000", "first pending word")
            data = front+u+"000"
        if k == right:
            backlog = "000"+"0000"*(p+q+1)
            validate(data, backlog+("0100" if u == "1" else ""), "second emission")
            data = backlog+("0100" if v == "1" else "")
        if k % 4 == 0:
            heads.append(data[:4])
        if data:
            data = data[1:]+(RULES[k % 4] if data[0] == "1" else "")
    return tuple(heads)


@dataclass(frozen=True)
class Report:
    backend: str
    flips: tuple
    contacts: tuple
    heads: tuple
    alarms: tuple
    column: str


def replay(p, q, word, *, cycles=1, right="0", backend="auto"):
    """One unbroken orbit including the full heartbeat column."""
    if cycles < 0:
        raise ValueError("negative cycle count")
    a, u, v = choices(word)
    first, second = steps(p, q)
    late = dates(p, q)[1]
    through = late+cycles
    end = through*TICKS+ANCHOR+len(VERTICAL)
    flips = tuple((k*PERIOD, 7) for k, b, c in ((first, a, u), (second, u, v)) if b != c)
    row = board(p, q, a+"1", through, right=right, backend=backend)
    windows = [(t, SENSOR, 1) for t in range(end)]
    windows.extend((n*PERIOD+ANCHOR, START, len(SPATIAL)) for n in range(4*through+1))
    windows.extend((j*TICKS, -7, 15) for j in range(through+1))
    windows.extend((k*PERIOD, 0, 10) for k in range(first, second+1, 4))
    windows.sort()
    engine, samples = sample(row, windows, backend, flips=flips)
    raw = {(t, site): value for (t, site, _), value in zip(windows, samples) if site != SENSOR}
    column = "".join(value for (_, site, _), value in zip(windows, samples) if site == SENSOR)
    contacts = []
    for k in range(first, second+1, 4):
        slot = raw[k*PERIOD, 0]
        old, new = a if k == first else u, u if k != second else v
        validate(slot, "1100000"+old+"01", ("ten-cell contact", k))
        contacts.append((k*PERIOD, slot[7], new))
    expected = model(p, q, word, through)
    heads, missing = [], []
    for j, data in enumerate(expected):
        t = j*TICKS
        cells = raw[t, -7]
        head = "".join(cells[7+i] for i in positions(p, q, j))
        occupied = column[t+MARK] == "1"
        validate(occupied, bool(data), ("occupied", j))
        validate(head, data or "0000", ("physical head", j))
        heads.append(head if occupied else "")
        if not occupied:
            missing.append(t+ANCHOR)
        if j == second//4:
            validate(cells[12]+cells[14], u+"1", "returned first word")
        if j >= late:
            validate(cells[14], v, ("surviving payload", j))
            validate(cells[7]+cells[10], v+"0" if (j-late) % 2 else "0"+v, ("cycle", j))
    alarms = tuple(starts(column))
    spatial = tuple(t for (t, site), value in raw.items() if site == START and value == SPATIAL)
    validate(alarms, tuple(missing), "every sensor tick")
    validate(spatial, alarms, "every spatial anchor")
    return Report(engine, flips, tuple(contacts), tuple(heads), alarms, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("word", help="input a alone or a followed by diagnostic choices u and v")
    parser.add_argument("--cycles", type=int, default=1)
    args = parser.parse_args()
    try:
        result = replay(args.p, args.q, args.word, cycles=args.cycles)
    except ValueError as exc:
        parser.error(str(exc))
    print("Edits", result.flips)
    print("Site 7 before and after each contact", result.contacts)
    print("Physical FIFO heads", result.heads)
    print("Alarm starts", result.alarms)
    print(result.backend)


if __name__ == "__main__":
    main()
