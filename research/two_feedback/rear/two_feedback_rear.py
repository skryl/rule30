"""Load two physical input bits and replay a Rule 30 NAND with rear storage."""
import argparse
from typing import NamedTuple

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent.recurrent_flow import BASE
from research.general.recurrent_program.recurrent_program import CLOCK, _ground
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.full.two_feedback_search import path


WIDTH = 439
MASK = (1 << WIDTH)-1
# Index Y + 2*PC + 4*(1-H). H is read directly at offset 403.
PACKETS = (
    0x5a830651480fec17d800fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6,
    0x4c00a2b669635b7346c88e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
    0x19ab42f90f1719c4f3a82ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
    0x4021d6117ce2e57e8f409ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6,
    0x320a1881723f236afc00fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6,
    0x3f6b5ac814ea82568088e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
    0x171d8d3d936b7ecc76482ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
    0x4976a7e1e20272202bc09ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6,
)
READ = (
    435664, 281171, 288807, 514055, 235267, 95906, 348582, 513991,
    289101, 513660, 376975, 472702, 110749, 316156, 359076, 363484,
    208172, 433831, 177602, 304250, 107132, 169643, 494935, 152697,
    364181, 99706, 443108, 292178, 354425, 470857, 134313, 332293,
    475477, 288849, 450154, 421032, 312040, 310531, 364815, 60060,
    288950, 473160, 518980, 269787, 192136, 171481, 281271, 374881,
    489596, 143843, 492011, 240529, 470819, 233328, 79227, 315871,
    219275, 461704, 85974, 115959, 102867, 282255, 441801, 438259,
    391323, 278357, 387708, 381140, 437649, 370680, 171974, 231404,
    370784, 433098, 174174, 443274, 349948, 114000, 447848, 419722,
    453634, 382260, 456920, 452570, 104458, 222579, 322018, 313937,
    507337, 115706, 494780, 332449, 350672, 108416, 169116, 391401,
    272551, 280358, 188850, 362256, 244782, 360150, 373053, 33412,
    435300, 280728, 391010, 21656, 242109, 398522, 350528, 275802,
    492686, 161822, 173314, 330337, 495826, 314244, 465258, 154969,
    374809, 308399, 99378, 108857, 421092, 520504, 288629, 134982,
)

WRITE = 450848
GATE = (CLOCK,)*8 + READ + (CLOCK,)*174


def packet(y, pc, rear):
    if any(b not in (0, 1) for b in (y, pc, rear)):
        raise ValueError("expected three bits")
    return PACKETS[y+2*pc+4*(1-rear)]


def check_prefix(z, width, codes, clocks):
    """Return the output word and certified width, allowing any right tail."""
    for q in codes:
        rows, widths, _ = path((z << 19) | q, 19+width, 13)
        z, width = rows[-1], widths[-1]
    if clocks:
        k = 19*clocks
        rows, widths, _ = path((z << k) | int(_ground(k), 2), width+k, 13*clocks)
        z, width = rows[-1], widths[-1]
    return z & MASK, width


def _finite(codes, data):
    """Return the exact needed prefix of the left half-line, then the data."""
    n = 19*len(codes)
    tape = fast(codes, 0, 1)[-n:] if n else ""
    return Row(tape+f"{data:0{WIDTH}b}"[::-1], -n)


def board(pc, rear, gates):
    """Restrict one infinite installation to the cone for the requested gates."""
    if pc not in (0, 1) or rear not in (0, 1) or gates < 0:
        raise ValueError("expected two bits and a nonnegative gate count")
    return _finite((CLOCK,)*258 + GATE*gates, BASE | (pc << 21) | (rear << 24))


def bridge(y, pc, rear, delay=0):
    """Store the front OR, delay in units of 208 ticks and read its complement."""
    if delay < 0:
        raise ValueError("expected a nonnegative delay")
    codes = (WRITE,) + (CLOCK,)*(163+16*delay+24) + READ + (CLOCK,)*174
    return _finite(codes, packet(y, pc, rear))


class Sample(NamedTuple):
    tick: int
    center: int
    y: int
    pc: int
    rear: int
    tap: int


def sample(row, turns, invert_at=None):
    """Evolve a single light cone. An optional intervention flips offset 365."""
    if not turns or min(turns) < 0 or any(a >= b for a, b in zip(turns, turns[1:])):
        raise ValueError("expected increasing nonnegative sample turns")
    if invert_at is not None and invert_at not in turns:
        raise ValueError("the edit must select a sample turn")
    lo, hi = -19*turns[-1], WIDTH-1+7*turns[-1]
    if row.start > lo:
        raise ValueError("left control prefix too short")
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    now, result = 0, []
    for n in turns:
        z = _evolve(z, 13*(n-now))
        now = n
        first = -19*n-lo
        word = (z >> first) & MASK
        y, pc, rear, tap = ((word >> j) & 1 for j in (40, 77, 403, 365))
        if n and word != packet(y, pc, rear):
            raise ValueError("the full packet has not returned at this turn")
        result.append(Sample(13*n, -6*n, y, pc, rear, tap))
        if n == invert_at:
            z ^= 1 << (first+365)
    return tuple(result)


def replay(pc, rear, gates):
    return sample(board(pc, rear, gates), tuple(258+310*i for i in range(gates+1)))


def delayed(y, pc, rear, delay=0, invert=False):
    key = 164 + 16*delay
    row = bridge(y, pc, rear, delay)
    return sample(row, (0, key, key+326), key if invert else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pc", type=int, choices=(0, 1))
    parser.add_argument("rear", type=int, choices=(0, 1))
    parser.add_argument("--gates", type=int, default=4)
    parser.add_argument("--store-y", type=int, choices=(0, 1))
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--invert", action="store_true")
    args = parser.parse_args()
    if args.store_y is None:
        if args.invert or args.delay:
            parser.error("select --store-y for the delayed inversion test")
        samples = replay(args.pc, args.rear, args.gates)
    else:
        samples = delayed(args.store_y, args.pc, args.rear, args.delay, args.invert)
    for x in samples:
        print(x)
