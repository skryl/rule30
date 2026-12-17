"""Eight-tick Rule 30 gate and a fixed-site detector of its first low."""

from research.coupler.dual.coupler_dual import TARGET, advance, symbol
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

NOTE = TARGET[2:10]
MEDIUM = 0xA29BAC460F013FD922DB


def recover():
    """Integrate one shortened ternary pulse westward around a spatial ring."""
    words = []
    w = NOTE
    while w not in words:
        words.append(w)
        w = advance(w+w[:1])
    if w != NOTE:
        raise AssertionError("transient ternary pulse")
    return len(words), sum((u[0] == "0") << ((-j) % len(words))
                           for j, u in enumerate(words))


def bit(i):
    return MEDIUM >> (i % 80) & 1


def prepare(word="", tail=None):
    """Use anchor at 1 so the output site is 0. Word begins on control 4."""
    data = "110"+word
    left = "".join(str(bit(-1-j)) for j in range(80))
    if tail is None:
        tail = "".join(str(bit(len(data)+j)) for j in range(80))
    return Row(data, 1, left, tail)


def pin(d):
    """Complement a single initial cell at offset d east of the anchor."""
    if d < 3:
        raise ValueError("a control must be at offset 3 or more")
    return prepare("".join(str(bit(i) ^ (i == d)) for i in range(3, d+1)))


def replay(row, cycles, backend="auto"):
    """Compare first sampled low, ternary pulses and first passive 00."""
    if cycles < 1:
        raise ValueError("positive cycle count required")
    used, lines = sample(row, [(t, 0, 5) for t in range(8*cycles+1)], backend)
    k = next((j for j in range(cycles) if lines[8*j][4] == "0"), None)
    stable = cycles if k is None else k
    trace = "".join(symbol(line[1:3]) for line in lines[:8*stable])
    if trace != NOTE*stable:
        raise AssertionError("ternary trace mismatch")
    column = "".join(line[0] for line in lines)
    t = column.find("00")+1 or None
    if t != (None if k is None else 8*(k+1)):
        raise AssertionError((k, t))
    return used, k, t


def veto(row, k, backend="auto"):
    """Diagnostic only. Raise a verified first low and watch until tick 8k+15."""
    used, lines = sample(row, [(t, 0, 5) for t in range(8*k+16)], backend,
                         flip=(8*k, 4))
    if "".join(line[4] for line in lines[:8*k+1:8]) != "1"*k+"0":
        raise ValueError("expected first low at the given cycle")
    if "00" in "".join(line[0] for line in lines):
        raise AssertionError("veto allowed a premature alarm")
    return used
