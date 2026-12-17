"""Rule 30 counts arbitrary timing words in the restricted Track Nine family."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay as commands
from research.moving_reel.sieve.moving_reel_sieve import PULSES
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def source(b, e, extent):
    binary(e)
    if (b not in ("0", "1") or extent < max(5, 4*len(e))
            or (9*extent+1) & (9*extent)):
        raise ValueError("need one veto bit, 4*len(e) <= extent, and 9*extent+1 a power of two")
    return "0".join("0"+b+"".join(a+"1" for a in e)+"1"*(2*(extent-len(e))+1))


def pair(a, c, size):
    return tuple(f"{q:0{size}b}"[::-1] for q in (a, c))


GAP = pair(0x7b4, 0x2d6, 11)
HIGH = pair(*PULSES[1], 99)
PULSE = pair(0x3fffffffeec7da7b4, 0x1316b2d6, 66)


def timing(b, e, extent):
    """Concatenate literal local templates. Only the length sets the padding."""
    slots = []
    for c in e:
        slots.extend([GAP, HIGH if c == "1" else GAP]+[GAP]*6)
    slots.extend([GAP]*(8*(7*extent+1-2*len(e))))
    slots.extend([PULSE, GAP, GAP] if b == "0" else [GAP]*8)
    return slots


def encode(slots, lo):
    """Reconstruct the western initial row from the two temporal traces."""
    west, east = ("".join(q) for q in zip(*slots))
    a, c = (int(s[::-1], 2) for s in (west, east))
    high = 1 << (len(west)-1)
    data = bytearray(6-lo)
    for j in range(5, lo-1, -1):
        data[j-lo] = 48+(a & 1)
        v = (a | c) ^ (a >> 1)
        if bit(246+j):
            v ^= high
        a, c = v, a
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.decode("ascii"), lo, left, right)


def install(b, e, extent=7, *, full=False):
    source(b, e, extent)
    periods = 7*extent+2
    lo = -17-2816*periods if full else -100-88*periods
    return encode(timing(b, e, extent), lo)


@dataclass(frozen=True)
class Reading:
    backend: str
    requests: int
    active: str
    first: int | None
    empty: int | None


def replay(b, e, extent=7, backend="auto", *, full=False, edits=False):
    w = source(b, e, extent)
    row = install(b, e, extent, full=full)
    limit = 7*extent+2
    end = 88*limit+44
    windows = [(t, -2, 4) for t in range(end+1)]
    windows += [(88*i+j, -17, 1) for i in range(limit+1) for j in (0, 1, 2, 16)]
    name, readings = sample(row, sorted(windows), backend)
    alarms = [i for i, s in enumerate(v for v in readings if len(v) == 4) if s == "0011"]
    pins = "".join(v for v in readings if len(v) == 1)

    # Read the variable delays from the orbit itself.
    pos, active = 0, ""
    for _ in e:
        v = pins[4*pos+3]
        active += v
        pos += 1+int(v)
    assert active == e

    # Compare every sparse triple, including dates beyond exhaustion.
    tag = commands("1"*9, w, 40*len(w)+64*limit+32)
    highs = set(tag.highs)
    for i in range(limit+1):
        j = 40*len(w)-30+64*i
        expected = "".join(str(int(j+d in highs)) for d in (0, 10, 20))
        assert pins[4*i:4*i+3] == expected
    if b == "1":
        assert not alarms and tag.empty is None
        return Reading(name, limit+1, active, None, None)
    at = 7*extent+1-len(e)+e.count("1")
    assert alarms == [88*at+22]
    assert tag.empty == 40*len(w)+64*at
    if edits:
        for i in range(3):
            assert first(row, "0011", alarms[0], backend, site=-2,
                         flip=(88*at+i, -17))[1] is None
    return Reading(name, limit+1, active, alarms[0], tag.empty)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("veto")
    parser.add_argument("timing")
    parser.add_argument("--extent", type=int, default=7)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    print(replay(args.veto, args.timing, args.extent, full=args.full, edits=args.edits))
