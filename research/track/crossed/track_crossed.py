"""Replay a pair of interacting variable-length slots in one Rule 30 row."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.brake.track_brake import Visit, place
from research.track.fork.track_fork import board, pack, pins, trim
from research.track.kiln.track_kiln import source
from research.track.signal.track_signal import encode

DATES = (51, 135, 219, 239, 259, 284, 1152)
WEST = 0x3EDD38A5CC69D686949F01E344875D4B543F585B8771814A9E10ADF1F4B8DCDA7748529D00293E2F90AC
ORIGINS = (790, 1623)
MOVED = (27, 75)
Y_PAIRS = (811, 871, 1644, 1704)
X_PAIRS = ((1530, 1145), (2251, 1219))


def location(i, r):
    k = 12*i+r
    return ORIGINS[MOVED.index(k)] if k in MOVED else 2464+place(1, i, r)


def install(w):
    if len(binary(w)) < 9:
        raise ValueError("need at least nine letters")
    cells = board(w, 0).data
    front = ["0"]*2464
    for i, j in zip((2, 6), ORIGINS, strict=True):
        lane = f"{WEST:0790b}"[::-1]+w[i]+"0"*39
        src = (12*i+3)*830
        if cells[src:src+830] != lane:
            raise AssertionError("unexpected western strip")
        front[j-790:j+40] = lane
        cells = cells[:src]+"0"*830+cells[src+830:]
    return Row("".join(front)+cells)


def final_windows():
    # Positions are in the moving frame. Convert each one to a physical site.
    for z in Y_PAIRS:
        for j, width in ((z-171, 2), (z, 2), (z-169, 8)):
            yield 284, j-284, width
    for z, pad in X_PAIRS:
        for j, width in ((z, 1), (z+212, 1), (pad, 6)):
            yield 1152, j-1152, width


def records(raw):
    return tuple(trim("".join(raw[i:i+3])) for i in range(0, len(raw), 3))


def replay(w, *, backend="auto"):
    """Full raw tapes for nine letters. Two prefix checks for longer words."""
    if len(w) < 9 or len(w) % 4 != 1:
        raise ValueError("use length 4t+1 with t >= 2")
    row = install(w)
    data = "".join(str(row[location(i, r)]) for i in range(len(w)) for r in range(2, 10))
    if data != encode(w):
        raise AssertionError("inlet")
    windows = [(t, location(i, r)+3-t, 37) for t in DATES[:5]
               for i in range(len(w)) for r in range(12)]
    _, raw = sample(row, windows+list(final_windows()), backend)
    heads = [pins(z) for z in raw[:len(windows)]]
    parts = [pack(heads[j:j+12]) for j in range(0, len(heads), 12)]
    snapshots = [tuple(parts[i:i+len(w)]) for i in range(0, len(parts), len(w))]
    snapshots.extend((records(raw[-18:-6]), records(raw[-6:])))
    visits = []
    for t, slots, (pops, cursor, tape) in zip(DATES, snapshots, source(w, 6, "11"), strict=True):
        observed = "".join(slots)
        if not tape.startswith(observed) or ((len(w) == 9 or t < 284) and observed != tape):
            raise AssertionError((t, slots, tape))
        visits.append(Visit(t, pops, cursor, observed, slots))
    return tuple(visits)


def diagnostic(x, y, *, backend="auto"):
    """Each test mode is 0, 1, or 2/3/4 for a one with a single cut."""
    if x not in range(5) or y not in range(5):
        raise ValueError("modes range from 0 to 4")
    a, b = int(x > 0), int(y > 0)
    f, g = int(x == 1), int(y == 1)
    row = install(f"00{a}000{b}00")
    contacts = ((239, 11), (259, 32), (284, 82))
    flips = [(t, z+j-t) for z, mode in zip(ORIGINS, (x, y), strict=True)
             for m, (t, j) in enumerate(contacts, 2) if mode == m]
    windows = [(t, z+j-t, 1) for t, j in contacts for z in ORIGINS]
    windows.extend((1152, z, 1) for z in (378, 590, 1099, 1311))
    _, raw = sample(row, windows, backend, flips=flips)
    # sample() changes a row immediately after reading it.
    for t, z in flips:
        k = windows.index((t, z, 1))
        if raw[k] != "1":
            raise AssertionError(("reset of a zero", x, y, t, z))
        raw[k] = "0"
    early = tuple("".join(raw[k:k+2]) for k in range(0, 6, 2))
    for j, event in enumerate(early, 2):
        expected = "".join(str(int(m == 1 or m > j)) for m in (x, y))
        if event != expected:
            raise AssertionError(("stored pair", x, y, event, expected))
    answer = "".join(raw[6:])
    if answer != f"{1-a}{a}{f & (1-b)}{b & (f | g)}":
        raise AssertionError(("joint read", x, y, answer))
    return early, answer


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("w")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--all-cuts", action="store_true")
    args = ap.parse_args()
    print("tick  source-pops  cursor  observed-length  last-record")
    for visit in replay(args.w, backend=args.backend):
        print(visit.tick, visit.pops, visit.cursor, len(visit.tape), visit.slots[-1] or "-")
    if len(args.w) != 9:
        print("The last two observations are prefixes.")
    if args.all_cuts:
        outcomes = [diagnostic(a, b, backend=args.backend)[1] for a, b in product(range(5), repeat=2)]
        print("25 diagnostic pairs, five modes per slot")
        for i in range(0, 25, 5):
            print(*outcomes[i:i+5])
