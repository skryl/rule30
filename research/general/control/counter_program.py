"""Chain signed operands with a control bit passed between zero tests.

python3 -m research counter_program --initial 0 -- '.:+' '-:+' '+:'
Each operand is consumed. Later operands are supplied in the same row.
"""
import argparse
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import MACRO, signs
from research.general.zero.zero_test import H, GUARD, TRIT, INVERSE, drive, wire


@dataclass(frozen=True)
class Stage:
    action: str
    word: str

    def __post_init__(self):
        if self.action not in MACRO or not set(self.word) <= MACRO.keys():
            raise ValueError("use +, - and . only")

    @property
    def slot(self):
        return (108*len(self.word)+162+31)//32

    @property
    def ticks(self):
        return 384*self.slot+36

    def body(self):
        adjust = MACRO[self.action]*3 + "BM"
        p = adjust + signs(self.word)*3 + "B"
        fill = 32*self.slot - 18*len(p)
        return H + GUARD + wire(p+" "*fill)

    def expected(self, old):
        """Reference only. Never used by the encoder."""
        h = self.word.count("+") - self.word.count("-")
        if h < int(self.action == "-"):
            raise ValueError("both possible adjusted operands must be nonnegative")
        return h + {"+": 1, "-": -1, ".": 0}[self.action]*old


@cache
def rewind(target, ticks):
    """Invert a known future word using only the clock and the schedule."""
    if not target:
        return ""
    n = (len(target)+7)//8
    cells = bytearray(packed(target.zfill(8*n)).to_bytes(n, "big"))
    trace = drive()
    for t in range(ticks-1, -1, -1):
        pair = trace[t%384]
        for i, y in enumerate(cells):
            x = INVERSE[(pair << 8)|y]
            cells[i] = x
            pair = x & 3
    return f"{int.from_bytes(cells, 'big'):0{8*n}b}"[::-1][-len(target):]


def encode(stages, initial=0, right="0"):
    if initial not in (0, 1):
        raise ValueError("expected one input bit")
    left = ""
    for stage in reversed(stages):
        left = rewind(left, stage.ticks) + stage.body()
    return Row(left+TRIT.states[initial], -len(left), "0", right)


def replay(stages, initial=0, right="0", backend="auto"):
    """Read both outputs and physical arrival times on one orbit.

    Check all candidate arrival times for the two possible inputs.
    The delayed arrival can happen after the next stage has started.
    """
    row = encode(stages, initial, right)
    points, windows = [], []
    t, j = 0, 0
    for s in stages:
        j -= len(s.body())
        arrivals = [t+384*s.slot+36*s.expected(old) for old in (0, 1)]
        windows.extend((a, j+a+67, 16) for a in arrivals)
        t += s.ticks
        windows.append((t, j+t, 16))
        points.append((s, t, j, arrivals))
    if not windows:
        return
    windows = sorted(set(windows))
    _, raws = sample(row, windows, backend)
    actual = dict(zip(windows, raws))
    bit = initial
    for s, t, j, arrivals in points:
        old = bit
        a = arrivals[old]
        assert actual[a, j+a+67, 16] == TRIT.states[2]
        bit = TRIT.states.index(actual[t, j+t, 16])
        value = s.expected(old)
        assert bit == int(value > 0)
        yield t, j+t+8, old, value, bit, a


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("stages", nargs="*", default=[".:+", "-:+", "+:"])
    args = parser.parse_args()
    try:
        program = [Stage(*s.split(":", 1)) for s in args.stages]
        print("    tick      site    input  adjusted  output   arrival")
        for t, j, old, value, out, a in replay(program, args.initial):
            print(f"{t:8d}  {j:8d}    {old:5d}  {value:8d}  {out:6d}  {a:8d}")
    except (TypeError, ValueError) as err:
        parser.error(str(err))
