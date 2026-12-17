"""Compare the three-tap walk on Rule 30 and a literal right shift.

The selected trial is replayed in full from six ticks before T through
sixteen ticks after F, using the period reduction for the starting row.
The reader is started locally before the opening pauses. No claim of
simulation through the giant absolute timestamp is made.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.track_flag.walk.track_flag_walk import Reader, address, date, offer
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base, panel


def previous(image, width):
    """Invert one truncated moving-frame row with a blank east."""
    if not 0 <= image < 1 << width:
        raise ValueError("row exceeds the supplied width")
    # Linear scan in bytes. Repeatedly extending a giant integer by one
    # bit has quadratic cost.
    bits = bytearray(f"{image:0{width}b}", "ascii")
    before = 0
    for i, letter in enumerate(bits):
        bit = (letter & 1) ^ bool(before & 3)
        bits[i] = 48+bit
        before = (before & 1)*2+bit
    result = int(bits, 2)
    if evolve(result, 1) != image:
        raise AssertionError("inverse row")
    return result


def ray_at(length, j):
    """The literal Walk.address minus t within a valid trial window."""
    lag = 2*length-2+(j >= -5)+(j >= -3)+min(6, max(0, (j+3-length)//3))
    return -2-lag


@dataclass(frozen=True)
class Trial:
    epoch: int
    duration: int
    backend: str
    count: int
    reports: tuple
    shifted: tuple
    final: str
    shifted_final: str
    quiet_pairs: int


def replay(program, word, label, backend="auto"):
    """Supply the epoch label including its low-end delimiter.

    For a fast independent replay we take a nonnegative residue relative
    to the full reset. This covers the positive and longer controls below.
    """
    c = clock(program)
    q = panel(program)
    e = base(c.period, label)
    request = offer(c, e)
    if request is None:
        raise ValueError("disabled trial")
    delay, height = request
    delta = body(word)+1+delay-height
    if delta < 0:
        raise ValueError("replay requires a nonnegative phase residue")
    t = date(c, e, request)
    m = 4*(e+1)
    for j in (-6, -5, -4, -3, -2, -1, 0, m-1, m, *(m+i for i in range(1, 17))):
        if address(program, t+j)-(t+j) != ray_at(m, j):
            raise AssertionError("local ray calculation")

    lo = ray_at(m, m+16)
    # Use the reduced header orbit at T−6. The east tail is blank,
    # so a clipped moving row suffices for every subsequent reading.
    age = c.period*delta+1-6
    width = len(q.header)-lo
    if age >= 0:
        _, (bits,) = sample(Row(q.header), [(age, lo+age, width)], backend)
    else:
        row = int(q.header[::-1], 2) << -lo
        for _ in range(-age):
            row = previous(row, width)
        bits = f"{row:0{width}b}"[::-1]
    windows = ((j+6, j+6+ray_at(m, j), 3) for j in range(-6, m+17))
    name, views = sample(Row(bits, lo), windows, backend)

    actual, passive = Reader(), Reader()
    static = encode(program, word, backend)
    hits, shifted, blanks = [], [], 0
    for j, view in enumerate(views, -6):
        i = ray_at(m, j)
        value = static[i] | static[i+1] << 1 | static[i+2] << 2
        if actual.read(int(view[::-1], 2)):
            hits.append(j)
        if passive.read(value):
            shifted.append(j)
        if 0 <= j < m and view[:2] == "00":
            blanks += 1
        if j == m:
            last = f"{value:03b}"[::-1]
    return Trial(e, m, name, len(views), tuple(hits), tuple(shifted),
                 views[m+6], last, blanks)


if __name__ == "__main__":
    p = Program(("",))
    for w in ("0", "1"):
        print(w, replay(p, w, "10"), flush=True)
