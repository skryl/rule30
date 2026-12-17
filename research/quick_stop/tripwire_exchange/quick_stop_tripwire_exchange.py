"""Raw Rule 30 replay of the natural Tripwire pulse and its controls.

The default run has no interventions. Each comparison copies one row
at tick 154 or 770. Site 3 is the only alarm detector.
"""
from typing import NamedTuple

from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.tripwire.quick_stop_tripwire import DATA, tape, write
from research.quick_stop.tripwire_window.quick_stop_tripwire_window import initial, step

SEED = 0x30832567DE20A432328E


class Observation(NamedTuple):
    packet: str
    rewrite: int
    empty: int
    alarm: int


def observe(data=None, packet=None):
    """Replace the three data cells or three pulse cells only if specified."""
    if data is not None and (not isinstance(data, int) or data not in range(8)):
        raise ValueError("data must be a three-bit word")
    if packet not in (None, False, True):
        raise ValueError("packet must be a Boolean")
    row, base = initial(SEED, 890)
    reference = row
    west = (1 << (base+29)) - 1
    desired = "1"
    clock = ""
    rewrite = empty = None
    for t in range(891):
        if t in (4, 22):
            assert row >> (base+(77 if t == 4 else 93)) & 1
        if t == 154:
            for k, i in enumerate(DATA):
                bit = row >> (base+i) & 1
                assert bit == (k == 0)
                if data is not None:
                    row ^= (bit ^ (data >> (2-k) & 1)) << (base+i)
        if t == 770:
            original = row >> (base+28) & 15
            assert original == (10 if data in (None, 0, 4) else 4)
            if packet is not None:
                # Change only sites 29, 30 and 31. Site 28 stays low.
                row ^= (original ^ (10 if packet else 4)) << (base+28)
            symbol = "".join(str(row >> (base+i) & 1) for i in range(28, 32))
        if t < 770:
            assert row >> (base+28) & 15 != 10
        if t <= 770:
            assert (row ^ reference) & west == 0
            reference = step(reference)
        if t % 11 == 0 and empty is None:
            z = row >> (base+1)
            assert tape(z) == desired
            if not desired:
                empty = t
            elif desired == "1":
                desired = write(z)
                if desired != "11":
                    assert desired == "10" and rewrite is None
                    rewrite = t
            else:
                desired = desired[1:]
        clock += str(row >> (base+3) & 1)
        if clock[-1] != EARLY[t % 11]:
            assert clock.endswith("11101") and "11101" not in clock[:-1]
            assert empty == t-21 and rewrite == t-54
            return Observation(symbol, rewrite, empty, t)
        row = step(row)
    raise AssertionError("missing alarm")


if __name__ == "__main__":
    print("Unedited run", observe())
    print("data   x28..31    10   empty   site 3    alarm with 0101 / 0010")
    for w in range(8):
        s, r, e, a = observe(w)
        print(f"{w:03b}     {s}     {r}    {e}      {a}             "
              f"{observe(w, True).alarm} / {observe(w, False).alarm}")
