"""Reed. A physical positive four-bit test with an unedited waiting cycle."""

from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LEFT = "".join(bit(118-j) for j in range(143))


def masks(active):
    """Overapproximate every eastern continuation by either bit at every step."""
    states = {v for v in range(256) if v % 16 == 8 and (v == 136) == active}
    for t in range(12):
        yield sum(1 << v for v in states)
        left = int(bit(118+39*t))
        if not left and any(v % 2 != int(bit(119+39*t)) for v in states):
            raise AssertionError(("escaped the base", active, t))
        states = {((2*w+left) ^ (w | (w >> 1))) % 256
                  for v in states for w in (v, v+256)}


def triple(a, b, c, m=0, right="0"):
    """Only offsets 7, 12, 20 depend on the three raw bits."""
    if m < 0 or any(v not in (0, 1) for v in (a, b, c)):
        raise ValueError("expected three bits and a nonnegative shift count")
    data = 0x108 + (a << 7) + (b << 12) + (c << 20)
    return Row(f"{data:030b}"[::-1], 81+143*m, LEFT, right)


def replay(row, ticks, backend="auto"):
    """Check all overlapping column pairs and every test through first acceptance."""
    b = row.start
    if ticks < 0 or b < 81 or (b-81) % 143:
        raise ValueError("invalid deadline or station location")
    windows = [(t, -2, b+10) for t in range(ticks+1)]
    used, rows = sample(row, windows, backend)
    inputs = []
    accepted = None
    for t in range(0, ticks+1, 11):
        prefix, data = rows[t][b+2:b+6], rows[t][b+6:b+10]
        if prefix != "0001":
            raise AssertionError(("rest", t, prefix))
        inputs.append(int(data[::-1], 2))
        fire = data == "0001"
        if t+8 <= ticks:
            port = rows[t+8][b+2:b+8]
            if (port[3] == "0") != fire or (fire and port != "011011"):
                raise AssertionError(("wicket", t, port))
        if fire:
            accepted = t
            break
    site = "".join(s[4] for s in rows)
    first = site.find("00")
    spatial = next((t for t, s in enumerate(rows) if s[:4] == "0011"), None)
    end = None if accepted is None else accepted+2*b+9
    if (None if first < 0 else first+1) != (end if end is not None and end <= ticks else None):
        raise AssertionError(("column", end, first))
    if spatial != (end+1 if end is not None and end < ticks else None):
        raise AssertionError(("spatial", end, spatial))
    return used, tuple(inputs), accepted, None if first < 0 else first+1


if __name__ == "__main__":
    for bits in product((0, 1), repeat=3):
        print(bits, replay(triple(*bits), 480))
