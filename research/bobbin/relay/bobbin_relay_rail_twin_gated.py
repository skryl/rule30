"""Two literal NAND operands and signed arithmetic on a moving pulse count.

The compiler copies fixed words. All results come from forward Rule 30.
No partial sums, speeds or underflow conditions enter the initial row.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PLUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

GATES = (
    0x30B0D7684D6D2C03BC4F57679407ADC416014971A81BFA633BF1FEB87CBDDBEE1DF,
    0x30B0D7684D6D2C03BC4F5767949EADC416014971A81BFA633BF1FEB87CBDDBEE1DF,
)
CODES = ("00", "01", "10", "11")
WIDTH = 1958
TICKS = 1365


@lru_cache(maxsize=8)
def record(code, prepared=True):
    """Least significant bit first, each raw gate followed by a speed record."""
    if code not in CODES:
        raise ValueError("expected 00, 01, 10 or 11")
    x = 0
    for j, (operand, speed) in enumerate(zip(code, (MINUS, PLUS))):
        gate = GATES[int(operand)]
        if prepared:
            gate = _prepare(PULSE[:4], gate, 266)
            speed = _prepare(PULSE[:4], speed, 713)
        x |= (gate | speed << 266) << (979*j)
    return x


def initial(bit, program=(), period=("11",)):
    """The single bit at site -2, a finite program and a nonempty periodic tail."""
    if bit not in (0, 1) or not period:
        raise ValueError("expected a bit and a nonempty period")
    prefix = (bit << 2) | (0x6DEDE << 3)
    length = 22 + WIDTH*len(program)
    for j, code in enumerate(program):
        prefix |= record(code) << (22 + WIDTH*j)
    left = "".join(f"{record(code):0{WIDTH}b}"[::-1] for code in period)
    return Row(f"{prefix:0{length}b}", 1-length, left)


def alarm(j):
    """A low here reports the first underflow. No count or marker is needed."""
    if j < 0:
        raise ValueError("expected a nonnegative instruction index")
    return 1354 + TICKS*j, -625 - 593*j


def monitor(row, length, *, backend="auto"):
    """Only the predetermined one-cell readings, including any after underflow."""
    if length <= 0:
        raise ValueError("expected a positive length")
    engine, samples = sample(row, [(*alarm(j), 1) for j in range(length)], backend)
    return engine, "".join(samples)


class Visit(NamedTuple):
    before: tuple[int, int]
    first_gate: tuple[int, int]
    second_gate: tuple[int, int]
    before_debit: tuple[int, int]
    raw_word: int


def observe(row, length, *, backend="auto"):
    """Decode four pulse profiles per instruction, stopping at the first zero credit.

    The count can rise by at most one per completed instruction. The extra
    two periods cover both speed records before the final debit. All windows
    are chosen before the replay, including those used for the marker bits.
    """
    if length <= 0:
        raise ValueError("expected a positive length")
    cuts = ((0, 0), (180, 266), (855, 1245), (1350, WIDTH))

    def window(j, cut, k, marker):
        t, n = cuts[cut]
        t += 4 + TICKS*j + 15*k + 5*marker
        n += 22 + WIDTH*j
        return t, t-n+1+marker, 1

    def raw(j):
        t = 4 + TICKS*j
        return t, t-(22 + WIDTH*j + WIDTH-1), WIDTH

    queries = sorted([raw(j) for j in range(length)] +
                     [window(j, cut, k, marker) for j in range(length)
                      for cut in range(4) for k in range(j+3) for marker in (0, 1)])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))

    def read(j, cut):
        for k in range(j+3):
            if cells[window(j, cut, k, 0)] == "0":
                return k, int(cells[window(j, cut, k, 1)])
        raise ValueError("missing pulse terminator")

    visits = []
    for j in range(length):
        v = Visit(*(read(j, cut) for cut in range(4)), int(cells[raw(j)], 2))
        visits.append(v)
        if not v.before_debit[0]:
            break
    return engine, visits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("program", nargs="*", choices=CODES)
    parser.add_argument("--visits", type=int, default=8)
    args = parser.parse_args()
    row = initial(args.bit, args.program)
    engine, visits = observe(row, args.visits)
    print(engine)
    print("index  before   NAND 1   NAND 2   credit   test at (tick, site)")
    for j, v in enumerate(visits):
        test = "low" if not v.before_debit[0] else "high"
        print(f"{j:5d}  {v.before}   {v.first_gate}   {v.second_gate}   "
              f"{v.before_debit}   {test} at {alarm(j)}")


if __name__ == "__main__":
    main()
