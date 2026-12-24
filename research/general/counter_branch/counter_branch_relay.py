"""A two-stage address choice on one 142-cell Rule 30 input."""
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WEST = 0x4C545548D409F870C46EC8FCA10C1382536E6403A01015355105261C84BE5DD10E694BF9C98C1B3E49C494954154C8C5FBC8ADE162273CD1DA117D20C3E6
PATCH = 0x36124BD4279787BD64D720501267D709DE3B
DATE = 46224
LIMIT = 22508
INPUTS = tuple(product((0, 1), repeat=3))


def initial(q, r, s):
    if (q, r, s) not in INPUTS:
        raise ValueError("expected Q, R, S bits")
    data = PATCH | (q << 133) | (r << 134) | (s << 139)
    return Row(f"{data:0142b}"[::-1], -134, left=f"{WEST:0498b}")


def address(q, r, s):
    return (17, 7677 if s else 7727) if q and r else (110, 22501)


def difference(x, y):
    """Compare rays from -134 through LIMIT."""
    return next((j-134 for j, (a, b) in enumerate(zip(x, y, strict=True)) if a != b), None)


def inspect(q, r, s, backend="auto"):
    row = initial(q, r, s)
    windows = [(2, -1, 1)] + [(t, -134-t, LIMIT+135) for t in range(DATE, DATE+25)]
    engine, (gate, *frames) = sample(row, windows, backend)
    a = q & r
    j, k = address(q, r, s)
    x, y, z, w = (frames[t] for t in (0, 6, 12, 24))
    if gate != str(a) or x[135] != gate:
        raise AssertionError("AND")
    if (difference(x, y), difference(x, z)) != (j, k):
        raise AssertionError("address")
    if x[134+k] != str(r if s else q) or x[134+1580] != str(a & s):
        raise AssertionError("multiplexer or three-input AND")
    if (a and y[134+1577] != str(s)) or x != w:
        raise AssertionError("second decision or return")
    select = r if s else q
    old = (q & r) if s else (q | r)
    if x[134+22505:134+22508] != f"1{select}{old}":
        raise AssertionError("shared receiver")
    if frames[1][134+22507] != str(1-(select | old)) or frames[3][134+22501] != str(select):
        raise AssertionError("NOR or second common output")
    for p, start, stop in [(6, 1, j)] + ([(12, 1577, k)] if a else []):
        if frames[p][134+stop] == frames[2*p][134+stop]:
            raise AssertionError("missing complement")
        if not all(any(f[134+i] == "1" for f in frames[:p]) for i in range(start, stop-1)):
            raise AssertionError("unexpected intervening zero column")
    if not all(any(f[134+i] == "1" for f in frames[:24]) for i in range(22501, 22508)):
        raise AssertionError("stalled receiver synchronization")
    return engine, x, y


def table(backend="auto"):
    result = {bits: inspect(*bits, backend) for bits in INPUTS}
    for q, r in product((0, 1), repeat=2):
        x = result[q, r, 0][1]
        y = result[q, r, 1][1]
        expected = 1577 if q and r else 22501 if q or r else None
        if difference(x, y) != expected:
            raise AssertionError("first difference from S")
    return result


def diagnostic(q, r, s, backend="auto"):
    """Change one cell after the early AND, or after the second decision."""
    row = initial(q, r, s)
    small = [(t, -134-t, 245) for t in (DATE, DATE+6)]
    _, (a, b) = sample(row, small, backend, flip=(2, -1))
    if difference(a, b) != (110 if q and r else 17):
        raise AssertionError("first decision flip")
    if q and r:
        # The alternative row may need up to twelve ticks per ray to synchronize.
        time = DATE+6+12*6200
        large = [(t, -134-t, 7727+135) for t in (time, time+12)]
        _, (c, d) = sample(row, large, backend, flip=(DATE+6, 1577-(DATE+6)))
        if difference(c, d) != (7727 if s else 7677):
            raise AssertionError("second decision flip")


if __name__ == "__main__":
    for pins, (name, first, _) in table().items():
        j, k = address(*pins)
        print(name, pins, "rays", j, k, "result", first[134+k], flush=True)
    for pins in INPUTS:
        diagnostic(*pins)
    print("Separate diagnostic flips exchanged both decisions.")
