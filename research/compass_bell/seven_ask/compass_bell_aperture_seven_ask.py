"""Read a binary record tape with a fixed stationary Rule 30 detector."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.seven_harbor import compass_bell_aperture_seven_harbor as harbor
from research.compass_bell.seven_quay import compass_bell_aperture_seven_quay as quay
from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well

TOGGLE = harbor.CLOCK
QUERY = "0" + "1"*29
ALARM = "11" + "01"*10 + "011"


def words(w):
    """The first bit seeds the register. The remaining bits are records."""
    if set(w)-set("01"):
        raise ValueError("binary input required")
    seed = 32 if w.startswith("1") else 33
    pulses = "1111" + "".join(QUERY+TOGGLE if c == "1" else TOGGLE*3 for c in w[1:])
    return seed, pulses


def rewind(pulses, radius):
    row = harbor.western(radius+1)
    for c in pulses[::-1]:
        row = harbor.rewind(row, int(c))
    return row


def encode(w):
    """Western period, first site, finite word, eastern period."""
    seed, pulses = words(w)
    radius = 286*len(pulses)+4
    west = tuple(c & 1 for c in harbor.columns()[5:])
    left = rewind(pulses, radius)
    return west, -radius, left[::-1]+tuple((seed >> i) & 1 for i in range(6)), (0,)


def prepare(w):
    """One record installs its own three literal flags or all zeros."""
    seed, _ = words(w)
    flags = [2]*4
    for c in w[1:]:
        flags.extend(2+int(c == "1" and j in (2, 15, 17)) for j in range(45))
    flags.append(2)
    east = tuple(((seed >> i) & 1)+2*(i == 2) for i in range(9))
    data = tuple(flags[:0:-1])+(3,)+east
    return well.Frame(len(data).bit_length(), 15, data)


@lru_cache(maxsize=None)
def cell(t, a, b, c):
    if min(a, b) >= 2 and c < 2:
        return (a ^ int(TOGGLE[(t+12) % 15]),)
    return quay._cell(t, a, b, c)


def predicted(w):
    """Independent two-state specification at record boundaries."""
    words(w)
    bit = w.startswith("1")
    hits = []
    for i, c in enumerate(w[1:]):
        if c == "1" and bit:
            hits.append(45*i+13)
        bit = c == "0" and not bit
    return tuple(hits)


def replay(w, extra=3, timed=False):
    """Check the entire eastern word and the single 25-site alarm at every tick."""
    if extra < 0:
        raise ValueError("negative tail length")
    seed, pulses = words(w)
    horizon = len(pulses)+15*extra
    radius = horizon+22
    west = rewind(pulses, radius)
    x = (seed << (radius+1)) | int("".join(map(str, west)), 2)
    target = int(ALARM[::-1], 2)
    mask = (1 << len(ALARM))-1
    frame = prepare(w)
    now, events = 0, []
    ticket = None
    for t in range(horizon+1):
        offset = t+len(pulses)
        live = int("".join(str(z & 1) for z in frame.data[offset:][::-1]), 2)
        if live != x >> radius:
            raise AssertionError(f"eastern mismatch at tick {t}")
        if ((x >> (radius-21)) & mask == target) != bool(t and ticket and ticket.phase):
            raise AssertionError(f"alarm mismatch at tick {t}")
        if t == horizon:
            break
        frame, ticket, elapsed = quay.advance(frame, timed=timed, cell=cell)
        if ticket:
            if timed:
                ticket = ticket._replace(index=now+ticket.index)
            events.append((t+1, ticket))
        if timed:
            now += elapsed
        x = (x << 1) ^ (x | (x >> 1))
    if tuple(t for t, p in events if p.phase) != predicted(w):
        raise AssertionError("record-level mismatch")
    return tuple(events)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="initial bit then binary record tape")
    parser.add_argument("--extra", type=int, default=3, help="visits beyond the last record")
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    for event in replay(args.word, args.extra, args.timed):
        print(*event)
