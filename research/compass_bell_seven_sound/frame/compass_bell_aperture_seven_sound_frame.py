"""One reference for all neutral prefixes and two active Tide bodies.

Source and timing checks use the full words. The packed Rule 30 sample
uses two small moving frames at contact, with an actual one-cell flip.
Lean proves the astronomical installations and the all-time results.
"""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE, date
from research.compass_bell_seven_sound.envelope.compass_bell_aperture_seven_sound_envelope import calibration, check
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import check as check_trace, trace
from research.compass_queue.overview.compass_queue import body, launch
from research.general.sparse_tag.sparse_tag import PROGRAM
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.tide.watch_head_canal_tide import raw, target

FACTOR = 6929


class Frame(NamedTuple):
    index: int
    epoch: int
    high: tuple[int, int]
    stride: int
    ray: int
    delay: int
    launch: int
    first: int
    end: int


def calendar(prefix, n):
    pos, neg = (raw(prefix, n, b) for b in (True, False))
    _, after, payload = target(n)
    index = len(pos)+after
    win = check(PROGRAM, 3, pos, neg, index)
    reverse, stride, odd = calibration(pos, neg, index)
    rank = launch(3*index, payload)
    high = tuple(body(raw("", n, b)) << (42*len(prefix)) for b in (True, False))
    age = launch(0, pos[:14*len(prefix)])
    if (reverse or any(h+age != launch(0, w) for h, w in zip(high, (pos, neg)))
            or (high[1]-high[0])*stride != odd << (3*index+1)):
        raise AssertionError("wrong rank or polarity")
    period = FACTOR*win.period
    epoch = period*(rank-high[0])
    delay = period*age
    stages = delay//533
    start, end = FACTOR*win.start, FACTOR*win.end
    first = date(start, 40*stages)
    ray = 40*epoch+320
    if (delay != 533*stages or epoch != delay+start or not 0 < delay < start
            or ray+start != 41*(start+7+13*40*stages)+33
            or first+2210*stages != date(epoch)
            or not start < first < first+98+1677*(start//4) < end):
        raise AssertionError("wrong moving frame")
    return Frame(index, epoch, high, stride, ray, delay, start, first, end)


def family(p, n):
    if p < 0:
        raise ValueError("negative prefix length")
    frames = [calendar("".join(bits), n) for bits in product("01", repeat=p)]
    if len({f[:5] for f in frames}) != 1:
        raise AssertionError("different installation")
    if any(len({v for v in column}) != 1 << p for column in list(zip(*frames))[5:8]):
        raise AssertionError("repeated date")
    return frames


def example(suffix):
    """Two frames of one bounded contact. Each diagnostic flips just the tap."""
    if suffix < 0:
        raise ValueError("negative suffix")
    epoch = 534
    origin = date(epoch)+160
    edge = origin+41*(epoch+7)
    port = edge+33
    block = sum(((COLUMNS[(edge-i) % 533] >> 6) & 1) << i for i in range(533))
    field = sum(block << i for i in range(0, edge+1, 533)) & ((1 << (edge+1))-1)
    base = field | (PLATE << (edge+1)) | ((1+2*suffix) << port)
    found = []
    for delay in (0, 533):
        start = epoch-delay
        due = date(start, 40*(delay//533))
        y = base >> delay
        off = y ^ (1 << (port-delay))
        if due+2210*(delay//533) != date(epoch):
            raise AssertionError("wrong date")
        for row, hit in ((y, True), (off, False)):
            result = check_trace(trace(row, origin, start, due+128), hit, due)
            found.append(result.two)
    return found


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix_length", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--example", action="store_true")
    args = parser.parse_args()
    fs = family(args.prefix_length, args.n)
    print("command", fs[0].index, "period", FACTOR << 35,
          "distinct launches and breaks", len(fs),
          "break spread bits", (max(f.first for f in fs)-min(f.first for f in fs)).bit_length())
    if args.example:
        print("two-site alarms at the small shifted contacts", example(0x5A3))
