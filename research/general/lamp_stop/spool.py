"""Exact local checks for the fitted cross-lane alarm.

The return calculation uses the east-to-west inverse, never a replay of
the astronomical prefix. Forward checks cover the last three gate ticks,
the 12-tick plate shadow and a scaled synthetic receiver contact.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.current import compass_bell_aperture_seven_sound_current as bell
from research.general.orbits import orbits
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row, binary


def lane(b, r):
    filler = "11100" * (6 + 2*r)
    return "0001111110" + filler + "11" + b + "00" + filler


def back(word, steps):
    """Prefix in east-to-west order, starting at the exact return."""
    q = tuple(map(int, word))
    for t in range(1, steps+1):
        b, c = ((k-2*t) % 5 < 3 for k in (-1, -2))
        previous = []
        for a in q:
            b, c = a ^ (b | c), b
            previous.append(b)
        q = previous
    return "".join(map(str, q))


@dataclass(frozen=True)
class Report:
    order: int
    contact: int
    mouth: int
    carry: int
    shadow: str
    gate: tuple
    comparison: tuple
    backend: str
    synthetic_break: int | None


def check(word, r=4, extra=0, backend="auto"):
    """Test a layout whose return covers all 32 plate rays."""
    if min(extra, r) < 0 or 75+20*r+extra <= 40+10*r+34+32:
        raise ValueError("choose radius and extra order covering the full plate")
    full = "".join(lane(b, r) for b in binary(word)+"1")
    d = len(full)+extra
    contact = 30*(1 << d)-12
    mouth = 41*contact+320
    i = (75+20*r)*len(word)+40+10*r+34
    suffix = back(full, 12)[i-23:i+1][::-1]
    p = int(suffix[0])
    assert p == int(word.count("0") % 2 == 0)
    assert int(suffix[::-1], 2) == (0xd374dd if p else 0x2388e2)
    initial = back(full, 15)[i-6:i+1][::-1]
    row = Row(initial, -3)
    windows = [(t, t-3, 7-2*t) for t in range(4)]
    name, raw = orbits.sample(row, windows, backend)
    _, changed = orbits.sample(row, windows, backend, flip=(1, 0))
    assert raw == [initial, f"01{p}10", f"10{1-p}", str(p)]
    assert changed == [initial, raw[1], f"10{p}", str(1-p)]
    plate = f"{bell.PLATE:032b}"[::-1]
    _, (shadow,) = orbits.sample(Row(plate+suffix), [(12, 12, 32)], backend)
    assert shadow[-4] == str(p)
    assert shadow[-20] == shadow[-22] == str(1-p)
    scaled = bell.replay(13, 0, bool(p), int(suffix[:0:-1], 2))
    assert scaled == (bell.date(13) if p else None)
    return Report(d, contact, mouth, p, shadow, tuple(raw), tuple(changed), name, scaled)


def any_suffix():
    """All five-bit continuations of the plate, independent of a ribbon."""
    for u in range(32):
        y = evolve(bell.PLATE | (u << 32), 12)
        assert (y >> 10 & 1) == (y >> 12 & 1) == (1-(u & 1))
    return 32


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--radius", type=int, default=4)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    info = check(args.word, args.radius, args.extra, args.backend)
    print("Return order", info.order, "contact age bits", info.contact.bit_length())
    print(info.backend, "gate", *info.gate, "single edit", *info.comparison)
    print("Initial western shadow at offsets -32 through -1", info.shadow)
    print("Plate continuations checked", any_suffix())
    print("Synthetic receiver break at contact age 13", info.synthetic_break)
