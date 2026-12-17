"""Drive Spark by a single delayed bit and compare all positive Rule 30 sites."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.seven_harbor import compass_bell_aperture_seven_harbor as harbor
from research.compass_bell.seven_quay import compass_bell_aperture_seven_quay as quay
from research.compass_bell.seven_spark import compass_bell_aperture_seven_spark as spark
from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well


EAST = 0xd6a552901152225a34d95d5470377f0e3d18520


def due(m):
    if m < 0:
        raise ValueError("nonnegative delay required")
    return 15*m + 11


def dormant(t, i):
    """Dormant time t, physical site i no farther east than site 138."""
    if i > 138:
        raise ValueError("beyond the rail")
    return (harbor.columns()[5+(138-i) % harbor.PERIOD] >> ((7+t) % 15)) & 1


def preload(m, bit, radius):
    """Return the physical sites from -radius through 156, low site in bit 0."""
    d = due(m)
    if bit not in (0, 1) or radius < 0:
        raise ValueError("binary input and nonnegative radius required")
    row = [dormant(d, -i) for i in range(radius+1)]
    row[0] ^= bit
    for t in reversed(range(d)):
        a, b = dormant(t, 0), dormant(t, 1)
        older = []
        for v in row:
            older.append(a)
            a, b = v ^ (a | b), a
        row = older
    return (EAST << (radius+1)) | int("".join(map(str, row)), 2)


def encode(m, bit):
    """Return western period, start site, written word, eastern period."""
    radius = 286*due(m)+4
    x = preload(m, bit, radius)
    west, _, east = spark.encode(0)
    return west, -radius, tuple((x >> i) & 1 for i in range(radius+157)), east


def prepare(m, bit):
    """The two cases have the same input to the right of the leading flag."""
    d = due(m)
    if bit not in (0, 1):
        raise ValueError("binary input required")
    flags = (2+bit,) + (2,)*(d-1)
    data = tuple(((EAST >> i) & 1)+2*(i == 2) for i in range(EAST.bit_length()+3))
    line = flags+(3,)+data
    return well.Frame(len(line).bit_length(), 15, line)


@lru_cache(maxsize=None)
def cell(t, a, b, c):
    """Profile for the Flare scanner. The first tagged bit holds its value."""
    if b >= 2 and c >= 2:
        return (a if a >= 2 else b,)
    if b >= 2 and a >= 2:
        if a == 3:
            return (2+int(harbor.CLOCK[(t+1) % 15]),)
        return (2+dormant(t+1, 0),)
    return quay._cell(t, a, b, c)


def replay(m, bit, visits, timed=False):
    """Run the two evolutions independently. Check the full live eastern word.

    Each returned tuple records the time when we tested for the detector
    and the generated one-hot source ticket, including its optional index.
    All ticks between tests are also checked for the six-site alarm.
    """
    radius = 15*visits+6
    x = preload(m, bit, radius)
    frame = prepare(m, bit)
    target = int(harbor.WORD[::-1], 2)
    now = 0
    tickets = []
    for t in range(15*visits):
        start = t+due(m)
        clock = frame.data[start] & 1
        word = int("".join(str(v & 1) for v in frame.data[start+1:][::-1]), 2)
        if 2*word + clock != x >> radius:
            raise AssertionError(f"eastern disagreement at {t}")
        frame, ticket, cost = quay.advance(frame, timed=timed, cell=cell)
        x = (x << 1) ^ (x | (x >> 1))
        found = (x >> (radius-2)) & 63 == target
        if found != bool(ticket and ticket.phase):
            raise AssertionError(f"alarm disagreement at {t+1}")
        if ticket:
            if timed:
                ticket = ticket._replace(index=now+ticket.index)
            tickets.append((t+1, ticket))
        if timed:
            now += cost
    return tuple(tickets)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("--visits", type=int, default=8)
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    for row in replay(args.m, args.bit, args.visits, args.timed):
        print(*row)
