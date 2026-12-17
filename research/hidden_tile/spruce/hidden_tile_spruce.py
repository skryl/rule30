"""A generated Queue result supplies a second raw Queue's input tape."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.mast.hidden_tile_mast import seed, wall
from research.hidden_tile.pine.hidden_tile_pine import _clock, profile
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CONTROL = 0x3e077d94e2181c589bbbad5ab0af3cbca0952b46e97df15a9de856b2e805e92b0544293541dc3c20023717308a0137bbbe6b0342e538f9e0e09cb25779853aeedac48d7f1563421726fc58c281e6997d7242e6fce45950e61205aebce694d47ba058a16fa69949152e9f5dc88a657efd35a74222697bf8c2636efdcd2ececdf8ad23a194ab180062e9985df9c1a8d03b7cc3e1fbb3698e48c1f51b2692f1020bf221c4d64c9f6ca7650e4f3fa4f9db78aa956aae980e26e6e05802b91960f1fb833869989fba10d38dedf15f05f29b310d9009ba21d9395803fa5adb9dcdee5510230e4a84e
TICKS = 1834
HEADER = 0x3DAC4126F
START = 6157
ORIGIN = -1178
CONTACTS = ((6, 72), (790, 849), (6157, -1149), (6255, -1056))


def walk(z, steps):
    for _ in range(steps):
        z ^= (z >> 1) | (z >> 2)
    return z


def tap(j):
    return (walk(HEADER, 2 << j) ^ HEADER).bit_length()-1


def packet(ticks, control):
    """Invert each step of the common low clock before the run."""
    x = 0
    for i in range(ticks):
        d = (control >> (ticks-1-i)) & 1
        w = 2*i
        cells = bytearray(x.to_bytes((w+7)//8, "little"))
        pair = d
        for k, byte in enumerate(cells):
            cells[k], pair = _BACK[pair][byte]
        x = ((int.from_bytes(cells, "little") % (1 << w)) << 2) | (d << 1)
    word = f"{x:0{2*ticks}b}"
    z = int(word[::-1], 2)
    pairs = []
    for _ in range(ticks):
        pairs.append(str(z & 3))
        z ^= (z >> 1) | (z >> 2)
    return "".join(pairs), word


@lru_cache(maxsize=1)
def _low():
    clock, strip = packet(TICKS, CONTROL)
    supply = _inverse("1", TICKS, clock) + strip
    tail = _inverse(supply, 2, "11") + "1"
    return _inverse(tail, 4321, _clock()) + f"{wall(4321):04321b}"[::-1]


def load(b):
    if b not in (0, 1):
        raise ValueError("expected one bit")
    tape = f"{seed(False, False, b):01665b}"[::-1]
    return Row(_low()+tape+profile(1), -26462, "01", WORDS[0])


def band(age, precision):
    lo = tap(precision)+1
    return f"{walk(HEADER, 2*(age-5)):034b}"[::-1][lo:33]


@dataclass(frozen=True)
class Result:
    backend: str
    bits: str
    first_band: str
    second_band: str
    flips: tuple[tuple[int, int], ...]


def replay(b=1, backend="auto", veto=None):
    row = load(b)
    if veto is not None and (not b or veto not in (0, 1, 2)):
        raise ValueError("select an earlier occupied contact, numbered 0 through 2")
    flips = () if veto is None else (CONTACTS[veto],)
    s = int(bool(b) and veto not in (0, 1))
    final = int(s and veto != 2)
    wait = 98 if s else 6
    precision = 9 if s else 6
    lo = tap(precision)+1
    windows = [(0, 66, 1), (6, 72, 1), (790, 849, 1), (4323, 1, 1),
               (START, ORIGIN+21, 12), (START, ORIGIN+29, 1), (START+1, ORIGIN+34, 1),
               (START+wait, ORIGIN+wait+lo, 33-lo), (6255, -1056, 1),
               (6256, ORIGIN+132, 1)]
    if not s:
        windows[8:8] = [(6164, ORIGIN+40, 1)]
    name, raw = sample(row, windows, backend, flips=flips)
    if not s and raw.pop(8) != "1":
        raise AssertionError("missing table at empty launch")
    incoming, writer, child, register, first, next_bit, table, second, end, upper = raw
    if incoming != str(b) or writer != str(b) or (b and veto != 0 and child != "0"):
        raise AssertionError("wrong initial Queue taps")
    if register != str(s) or next_bit != str(s) or end != str(final):
        raise AssertionError("wrong physical transfer")
    if first != band(5+2*s, 6) or table != "1":
        raise AssertionError("wrong second input launch")
    expected = band(56 if s else 8, precision)
    if veto == 2:
        if second == expected or second[29-lo] == expected[29-lo]:
            raise AssertionError("writer veto did not disrupt later parse")
    elif second != expected or (s and upper != "1"):
        raise AssertionError("wrong child launch")
    return Result(name, incoming+register+next_bit+end, first, second, flips)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("b", type=int, nargs="?", default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", type=int, choices=(0, 1, 2))
    print(replay(**vars(p.parse_args())))
