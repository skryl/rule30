"""Read a physical parity counter through a three-tick break and one bit.

The compiler only reads literal instructions, their count and one input
bit. As in the Lean theorems, supply a legal program (no underflow).
The detector watches every tick from time zero. The optional numerical
decoder uses the time of the break and is external to the board.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_clock_rail_parity as parity
from research.general.lamp_stop.quint_digit import OPEN
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

STOCK = 0xC2A2E3C185261DF
NORMAL = "100110011000"


@dataclass(frozen=True)
class Meter:
    size: int
    delay: int
    blocks: int
    offset: int
    base: int

    def decode(self, tick, bit):
        """Recover the final counter if tick is the first start of 101."""
        i, residue = divmod(tick-self.base, 60)
        if bit not in (0, 1) or residue or not 0 <= i <= self.size:
            raise ValueError("invalid report for this program length")
        return 2*i + 1 - (bit ^ (i % 2))


def layout(size):
    if size < 0:
        raise ValueError("expected a nonnegative program length")
    delay = 352+645*size
    blocks = (5*delay+75)//60
    offset = 521+905*size+60*blocks-1-delay
    return Meter(size, delay, blocks, offset, delay+180*blocks+52)


@lru_cache(maxsize=8)
def _endpoint(size):
    """Prewind the launch and the repeating stock once per length."""
    k = parity._Compiler()
    k.append(0, 0, parity.PULSE*(43*size)+parity.PULSE[:4])
    k.append(*OPEN)
    word, planes = k.word, k.planes
    k.append(STOCK, 60, "")
    if k.planes != planes or k.width != 559:
        raise AssertionError("terminal failed to close on the 60-cell boundary")
    return f"{word:0499b}", f"{k.word >> 499:060b}"[::-1]


def install(program, a, *, pad=True):
    """At most three trailing holds align every board to one absolute phase."""
    if pad:
        program += "."*(-len(program) % 4)
    records = parity._data(program, a)
    meter = layout(len(program))
    coupler, left = _endpoint(meter.size)
    data = coupler+records
    return meter, Row(data, meter.offset+1-len(data), left, "0")


@dataclass(frozen=True)
class Report:
    engine: str
    tick: int
    bit: int
    decoded: int


def read(program, a, *, pad=True, backend="auto"):
    """Use one orbit, with a horizon from program length alone."""
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    m, row = install(program, a, pad=pad)
    # At most one extra pulse per instruction. Sample both sites in a
    # single five-cell window so the data needs no second run or edits.
    horizon = m.base+60*m.size+2
    engine, windows = sample(row, ((t, 0, 5) for t in range(horizon+1)), backend)
    trace = "".join(w[0] for w in windows)
    tick = trace.find("101")
    if tick < 0:
        raise ValueError("missing report, check for underflow")
    if any(c != NORMAL[(t-m.delay) % 12] for t, c in enumerate(trace[:tick+2])):
        raise ValueError("broken clock before report, check for underflow")
    bit = int(windows[tick][4])
    return Report(engine, tick, bit, m.decode(tick, bit))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("program", help="legal script over +-.~OEoe")
    p.add_argument("a", type=int, choices=(0, 1))
    p.add_argument("--no-pad", action="store_true", help="allow a length-dependent clock phase")
    p.add_argument("--second", action="store_true",
                   help="append O to expose bit 1 of the original result, active low")
    args = p.parse_args()
    out = read(args.program+("O" if args.second else ""), args.a, pad=not args.no_pad)
    print(out)
    if args.second:
        print("Original second-lowest bit", 1-out.bit)
