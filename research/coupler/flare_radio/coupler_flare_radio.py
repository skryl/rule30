"""A single-column Flare receiver timed from its first double zero."""
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.flare_mark.coupler_flare_mark import board, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


FIELDS = (189, 188, 186, 183)
REFERENCE = 0x191E3B9DDC362A029DB6404687D58DC244233A45CF52498D41
BACKGROUND = "".join(bit(241-i) for i in range(143))
OFFSETS = (272, 286, 299, 339)
DECODE = {
    "0000": "0110",
    "1011": "1110",
    "1001": "0010",
    "0010": "1010",
    "0110": "0100",
    "0011": "1100",
    "0100": "0000",
    "1010": "1000",
    "0111": "0111",
    "1110": "1111",
    "1111": "0011",
    "1100": "1011",
    "0001": "0101",
    "0101": "1101",
    "1000": "0001",
    "1101": "1001",
}


def transmitter(data):
    """All four bits are literal initial cells on this separate installation."""
    if len(binary(data)) != 4:
        raise ValueError("expected four message bits")
    patch = list(f"{REFERENCE:0197b}"[::-1])
    for i, value in zip(FIELDS, data, strict=True):
        patch[i] = value
    return Row("".join(patch), 9, BACKGROUND)


@dataclass(frozen=True)
class Reading:
    accepted: bool
    data: str


def receive(column):
    """No absolute clock, input row, sender coordinate or expected date."""
    samples = iter(column)
    last = "1"
    for value in samples:
        if last == value == "0":
            break
        last = value
    else:
        return None
    signature = ""
    for offset, value in enumerate(samples, 2):
        if offset == 93:
            first = value
        if offset == 94:
            accepted = first == value == "1"
        if offset in OFFSETS:
            signature += value
        if offset == OFFSETS[-1]:
            return Reading(accepted, DECODE[signature])
    return None


def column(row, backend="auto", flips=(), ticks=2000):
    """The replay limit bounds only the independent finite test."""
    return sample(row, [(t, 2, 1) for t in range(ticks)], backend, flips=flips)[1]


def replay(mask, backend="auto"):
    """Compare diagnostic toggles against a separately initialized row."""
    data = word(mask)
    edits = [(170, 9+i) for j, i in enumerate(FIELDS) if mask >> j & 1]
    direct = column(transmitter(data), backend, ticks=1830)
    full = column(board(1), backend, flips=edits)
    if full[170:] != direct:
        raise AssertionError("transmitter differs from the edited trajectory")
    expected = Reading(data == "0110", data)
    if receive(direct) != expected or receive(full) != expected:
        raise AssertionError("incorrect single-column readout")
    return expected


if __name__ == "__main__":
    for fault in range(16):
        print(word(fault), replay(fault))
