"""Finite assisted Swift film with fixed-address single-bit assignments.

Every wire reads exactly one earlier site. The western tape, sample
times, and whether to read the east or a returned lamp are fixed before
the initial bits are known. The small cases use compressed local dates.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import cone, sample
from research.penta.cord.penta_cord import wired
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE
from research.penta_toll_swift.overview.penta_toll_swift import PACKETS, SPATIAL, STATES, bits, install, triple
from research.general.rule30.rule30 import Row

LENGTH = 2*PERIOD
ADMIT = LENGTH-344


def ray(j):
    """The raw sample for a positive slot j, on its left-going light ray."""
    if j < 1:
        raise ValueError("expected a positive slot number")
    return 69534*j-63, 69540*j-61


def payload(word, backend="auto"):
    """Write only the leading cell of each six-site group, starting at 8."""
    if set(word)-{"0", "1"}:
        raise ValueError("expected binary preload")
    data = ["0"]*(6*len(word))
    for j in range(len(word), 0, -1):
        t, x = ray(j)
        a = sample(Row("".join(data), 8), [(t, x, 1)], backend)[1][0]
        if a != word[j-1]:
            data[6*(j-1)] = "1"
    return "".join(data)


class Readout(NamedTuple):
    backend: str
    input_bits: str
    arrivals: str
    taps: str
    reports: tuple
    changes: tuple


def run(program, modes, delay, word, backend="auto"):
    """Modes are east E, held lamp H, or closed -. Slot zero is always low."""
    program = tuple(program)
    n = len(program)
    if (n == 0 or delay < 1 or len(modes) != n or modes[0] != "-" or
            set(modes)-set("-EH") or len(word) >= n):
        raise ValueError("invalid schedule")
    admissions = tuple(m != "-" for m in modes[1:])+(False,)
    row = install(payload(word, backend), program, backend=backend, admissions=admissions)
    events = []
    for j in range(n):
        t = LENGTH*j
        events.append((t, 0, 8, ("entry", j)))
        for i, off in enumerate((5, 8, PERIOD+8)):
            events.append((t+off, -1, 1, ("lamp", 3*j+i)))
        for half in range(2):
            events.append((t+half*PERIOD+ANCHOR, PLATE, len(SPATIAL), ("plate", 2*j+half)))
        if j:
            events.append((*ray(j), 1, ("east", j)))
        if j+1 < n:
            events.append((t+ADMIT, 220, 1, ("before", j+1)))
            if admissions[j]:
                if modes[j+1] == "E":
                    source = ("east", j+1)
                elif j+1 < delay:
                    source = ("zero", 0)
                else:
                    source = ("lamp", (j+1-delay)//3)
                events.append((t+ADMIT, 220, 0, source))
            events.append((t+ADMIT, 220, 1, ("after", j+1)))
    # Stable time sort preserves before/write/after order.
    events.sort(key=lambda a: a[0])
    lo = min(x-t for t, x, _, _ in events)
    hi = max(x+t+max(1, w) for t, x, w, _ in events)
    samples = {("zero", 0): (0, 1)}
    addresses, count = [], 2
    for t, x, w, key in events:
        if w:
            samples[key] = count, w
            count += w
            addresses.append((t, x-t-lo, w))
        else:
            addr, width = samples[key]
            if width != 1:
                raise AssertionError("expected a previously read single bit")
            addresses.append((t, x-t-lo, 0, addr))
    name, data = wired(cone(row, lo, hi), addresses, backend)

    def read(kind, i):
        addr, size = samples[kind, i]
        return data[addr:addr+size]

    initial = "".join(read("east", j) for j in range(1, n))
    if initial != word.ljust(n-1, "0"):
        raise AssertionError(("input", initial))
    alarms, changes = [], []
    q, b, received, taps = 0, 0, "", ""
    for j, (mode, switch) in enumerate(program):
        if read("entry", j) != bits(PACKETS[STATES[2*q+b]], 8):
            raise AssertionError(("packet", j))
        lights = "".join(read("lamp", 3*j+i) for i in range(3))
        if lights != triple(mode, q, b):
            raise AssertionError(("lamps", j, lights))
        taps += lights
        hit = mode == "stop" and b and not q
        if (read("plate", 2*j) == SPATIAL) != hit or read("plate", 2*j+1) == SPATIAL:
            raise AssertionError(("detector", j))
        if hit:
            alarms.append(LENGTH*j+ANCHOR)
        received += str(b)
        if j+1 < n:
            before, after = read("before", j+1), read("after", j+1)
            held = "0" if j+1 < delay else taps[(j+1-delay)//3]
            expected = {"E": initial[j], "H": held, "-": before}[modes[j+1]]
            if after != expected:
                raise AssertionError(("assignment", j, expected, after))
            if after != before:
                changes.append((LENGTH*j+ADMIT, 220))
            q, b = q ^ (b and switch), int(admissions[j] and after == "1")
    return Readout(name, initial, received, taps, tuple(alarms), tuple(changes))


def feedback(word, backend="auto"):
    """The first tap of slot 1 is held at slots 10 through 12."""
    program = (("skip", False), ("triple", False)) + (("skip", False),)*8 + (("stop", False),)*3
    return run(program, "-E--------H--", 1, word, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for bit in "01":
        print(feedback(bit, args.backend), flush=True)
