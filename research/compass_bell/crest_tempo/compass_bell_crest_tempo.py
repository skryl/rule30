"""Program a 39- or 52-tick recurrent moving Rule 30 pulse."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_five import compass_bell_crest_five as five
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PACKET = 394239
CYCLES = ((636, 671, 958), (892, 31, 622, 318))
WORD = "01100"


@lru_cache(maxsize=1)
def stock():
    """Complete the western stock by left permutivity."""
    z = w = PACKET
    for _ in range(13288-19):
        z <<= 1
        z |= (five.tick13(z) ^ (z >> 19)) & 1
        z %= 1 << 26
        w = 2*w+(z & 1)
    value = five.cells(13288, w)
    if value[:26] != value[12238:12264]:
        raise AssertionError("bad overlap")
    return value


def install(ops):
    """Send Five instructions to a register initially in state c."""
    orders = binary(ops)+"0001"
    k = len(orders)
    blocks = (1696*k+12237)//12238
    p = five.stamp(0)[:12238]
    data = (p*blocks+p[:8238]+stock()+five.cells(7, 124))[19*k:]
    for c in reversed(orders):
        b = int(c)
        tone = "".join(str((five.PINS[b] >> (2*t)) & 3) for t in range(13))
        data = _inverse(data, 13, tone.ljust(17, "0"))[39:]+five.cells(19, five.PACKETS[b])
    if len(data)+5 != 21538+12238*blocks:
        raise AssertionError("wrong patch size")
    return Row(data+five.cells(5, five.WORDS5[2]), 7+6*k-len(data), p[::-1], "0")


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    release: int
    elapsed: int
    delay: int
    pulses: int
    switched: int | None


def replay(ops, ticks, backend="auto", switch=None):
    """Read every ordinary tick from release. Switch at renewal n if requested."""
    row = install(ops)
    k = len(ops)+4
    start = 13*k
    if ticks < 0:
        raise ValueError("negative duration")
    _, end = five.check(row, 7+6*k, ops+"0001", 2, backend)
    if end not in (0, 2):
        raise ValueError("expected a Five formula starting at c")
    slow = end == 0
    delay = 13*len(CYCLES[slow])
    at = None if switch is None else delay*switch
    if at is not None and not 0 <= at < ticks:
        raise ValueError("switch outside replay")
    edit = None if at is None else (start+at, 8-6*at//13)
    windows = []
    for t in range(ticks+1):
        j = -(6*t//13)
        windows.append((start+t, j-3, 5))
        if t%13 == 0:
            windows.append((start+t, j-19, 29))
    name, raw = sample(row, windows, backend, flip=edit)
    count = 0
    for (when, _, width), bits in zip(windows, raw):
        t = when-start
        changed = at is not None and t > at
        cycle = CYCLES[slow ^ changed]
        elapsed = t-at if changed else t
        if width == 5:
            seen = bits == WORD
            if seen != (elapsed % (13*len(cycle)) == 0):
                raise AssertionError(("unexpected detector output", t, bits))
            count += seen
        else:
            register = cycle[elapsed//13 % len(cycle)]
            if bits != five.cells(19, PACKET)+five.cells(10, register):
                raise AssertionError(("incorrect register", t, bits))
    return Result(name, len(row.data), start, ticks, delay, count, at)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops")
    parser.add_argument("--ticks", type=int, default=2000)
    parser.add_argument("--switch", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.ops, args.ticks, args.backend, args.switch))
