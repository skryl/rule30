"""Read or change a third generated bit at +7 on the same Horn orbit."""

from argparse import ArgumentParser

from research.cyclic.scan_horn.cyclic_scan_horn import (ANCHOR, MARK, PERIOD, RULES, SENSOR, SPATIAL, START, TICKS,
                              VERTICAL, board, dates, positions, starts, validate)
from research.cyclic.scan_horn_refeed.cyclic_scan_horn_refeed import Report, model as prior, steps
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def settings(word):
    if len(binary(word)) == 1:
        return word*4
    if len(word) != 4:
        raise ValueError("give a single source bit or four bits auvw")
    return word


def contact(p, q, r):
    if r < 0:
        raise ValueError("negative return number")
    return dates(p, q)[1]+2*r


def model(p, q, r, word, cycles):
    """At the third port delete 1000 or inject it at a vacant contact."""
    a, u, v, w = settings(word)
    j = contact(p, q, r)
    if cycles < 1:
        raise ValueError("need a subsequent visit")
    heads = list(prior(p, q, a+u+v, j))
    data = heads[-1]
    validate(data, "0100" if v == "1" else "", "pre-contact source")
    for rule in RULES[:2]:
        if data:
            data = data[1:]+(rule if data[0] == "1" else "")
    validate(data, "001000" if v == "1" else "", "partial source")
    if v == "1":
        data = data[:2]+("1000" if w == "1" else "")
        for rule in RULES[2:]:
            data = data[1:]+(rule if data[0] == "1" else "")
    elif w == "1":
        # Explicit injection into an empty register, at the next boundary.
        data = "1000"
    for _ in range(cycles):
        heads.append(data)
        for rule in RULES:
            if data:
                data = data[1:]+(rule if data[0] == "1" else "")
    return tuple(heads)


def replay(p, q, r, word, *, cycles=2, right="0", backend="auto"):
    a, u, v, w = settings(word)
    expected = model(p, q, r, word, cycles)
    last = len(expected)-1
    left, middle = steps(p, q)
    late = dates(p, q)[1]
    k = 4*contact(p, q, r)+2
    assignments = ((left, a, u), (middle, u, v), (k, v, w))
    flips = tuple((n*PERIOD, 7) for n, old, new in assignments if old != new)
    row = board(p, q, a+"1", last, right=right, backend=backend)
    end = last*TICKS+ANCHOR+len(VERTICAL)
    points = [(t, SENSOR, 1) for t in range(end)]
    points.extend((n*PERIOD+ANCHOR, START, len(SPATIAL)) for n in range(4*last+1))
    points.extend((j*TICKS, -7, 15) for j in range(last+1))
    points.extend((n*PERIOD, 0, 10) for n in range(left, middle+1, 4))
    for j in range(late, last, 2):
        t = j*TICKS+2*PERIOD
        points.append((t, 0, 10))
        points.append((t+1, 0, 10))
    points.sort()
    engine, values = sample(row, points, backend, flips=flips)
    raw = {(t, site): z for (t, site, _), z in zip(points, values) if site != SENSOR}
    column = "".join(z for (_, site, _), z in zip(points, values) if site == SENSOR)
    contacts = []
    for n in range(left, middle+1, 4):
        old, new = a if n == left else u, u if n != middle else v
        validate(raw[n*PERIOD, 0], "1100000"+old+"01", ("prior contact", n))
        contacts.append((n*PERIOD, old, new))
    for j in range(late, last, 2):
        t = j*TICKS+2*PERIOD
        old, new = v if t <= k*PERIOD else w, v if t < k*PERIOD else w
        validate(raw[t, 0], "1100000"+str(1-int(old))+"01", ("halfway contact", j))
        written = raw[t+1, 0]
        validate(written[8]+written[3:6], new+"000", ("third payload", j))
        contacts.append((t, old, new))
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
    alarms = tuple(starts(column))
    spatial = tuple(t for (t, site), z in raw.items() if site == START and z == SPATIAL)
    validate(alarms, tuple(missing), "all sensor windows")
    validate(spatial, alarms, "all spatial anchors")
    return Report(engine, flips, tuple(contacts), tuple(heads), alarms, column)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("word", help="a for the ordinary run or a,u,v,w as four bits")
    parser.add_argument("--cycles", type=int, default=2)
    args = parser.parse_args()
    run = replay(args.p, args.q, args.r, args.word, cycles=args.cycles)
    print("Flips", run.flips)
    print("Contacts", run.contacts)
    print("Heads", run.heads)
    print("Alarms", run.alarms)
