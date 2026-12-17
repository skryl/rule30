"""Fixed local observation for Oak. The scanner uses no counter or round schedule."""

from research.general.rule30.rule30 import binary

STATION = -8720
LENGTH = 31291
_STOCK = 863665196630573900275863889223
_PROBE = 5521+116352+65-23


def wave(marked, t):
    """Bit at the common station t ticks after the start of a certified segment."""
    if t < 0:
        raise ValueError("negative sample")
    if t >= 53:
        return str(_STOCK >> ((95+_PROBE-t+11*(15+t)) % 101) & 1)
    if t in (44, 46, 48):
        return "0" if marked else "1"
    return str(0x100796A68C395C >> t & 1)


WORD = "".join(wave(True, 45+i) for i in range(LENGTH))


def matches(bits):
    """Yield start ticks, including overlapping windows. The answer arrives 31,290 ticks later."""
    binary(bits)
    i = bits.find(WORD)
    while i != -1:
        yield i
        i = bits.find(WORD, i+1)
