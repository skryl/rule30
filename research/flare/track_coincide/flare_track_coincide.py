"""A recurrent Rule 30 coincidence gate for three raw command taps.

The arbitrary-input theorem needs a physical source that supplies the taps.
Two literal patches witness the delivery interface for X(00) and X(01).
"""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay as tag_replay
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ROOT = REPO_ROOT
ALL = 8333
LEFT = "".join(str(bit(14-i)) for i in range(143))


def install(seed, shift=0):
    if min(seed, shift) < 0:
        raise ValueError("expected a nonnegative patch and shift")
    return Row(f"{seed:b}"[::-1], 120+143*shift, LEFT)


def seed(b):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return 0x10EE90D if b else 0x10EED0D


def slot(j):
    """Five payload slots per seven frames. The left pin is low in spacers."""
    k, p = divmod(j, 7)
    r = (0, None, 1, 2, 3, None, 4)[p]
    return None if r is None else 5*k+r


@cache
def prefixes():
    """Generate the Lean mask from scratch by closing a 16-bit strip.

    Keep all continuations consistent with previous clean samples.
    In the starting phase, the exposed bit two ticks later must be high.
    """
    active = set(range(1 << 16))
    while True:
        old = active
        for t in range(11):
            west = bit(14+39*t)
            active = {((z << 1 | west) ^ (z | z >> 1 | b << 15)) & 65535
                      for z in active if (t != 2 or z & 1) and (t != 8 or not z & 1)
                      for b in (0, 1)}
        if old == active:
            break

    def exposed(z):
        for _ in range(2):
            z = (z << 1 | 1) ^ (z | z >> 1)
        return z & 1

    return frozenset(z for z in active if exposed(z))


def certificate():
    src = (ROOT / "Rule30/FlareTrackCoincide.lean").read_text()
    literal = src.split("def ready : Nat := ", 1)[1].splitlines()[0]
    if int(literal, 16) != sum(1 << z for z in prefixes()):
        raise AssertionError("prefix mask")
    return len(prefixes())


@dataclass(frozen=True)
class Reading:
    codes: str
    station: int
    first_00_end: int
    spatial: int
    backend: str


def replay(y, frames, shift=0, *, backend="auto"):
    """No resets, external data or intermediate edits."""
    if frames < 1 or y % 65536 not in prefixes():
        raise ValueError("expected an armed patch and a positive frame count")
    x = install(y, shift)
    at = 11*(frames-1) + 248 + 286*shift
    windows = [(t, -2, 5) for t in range(at+2)]
    windows += [(11*i+t, x.start+offset, 1) for i in range(frames)
                for t, offset in ((0, 6), (1, 6), (5, 2))]
    windows.sort()
    name, raw = sample(x, windows, backend)
    west = [r for r in raw if len(r) == 5]
    pins = [int(r) for r in raw if len(r) == 1]
    codes = "".join(str(a+2*b+4*c) for a, b, c in zip(pins[::3], pins[1::3], pins[2::3]))
    trace = "".join(r[-1] for r in west)
    t = first_end(trace, "00")
    lamp = next((i for i, r in enumerate(west) if r.startswith("0011")), None)
    if codes.find("7") != frames-1 or t != at or first_break(trace) != t or lamp != at+1:
        raise AssertionError(("arrival", codes, t, lamp))
    return Reading(codes, x.start, t, lamp, name)


def pair(b, shift=0, payload="00100", *, backend="auto"):
    """Check the pin interface against a separate raw cyclic tag replay."""
    r = replay(seed(b), 10, shift, backend=backend)
    q = tag_replay(payload, f"0{b}", 81)
    if q.empty != 80:
        raise AssertionError("source exhaustion")
    for j, raw in enumerate(r.codes):
        i = slot(j)
        if i is None:
            if int(raw) & 1:
                raise AssertionError("spacer")
            continue
        expected = sum((8*i+k in q.highs) << p for p, k in enumerate((22, 12, 2)))
        if int(raw) != expected:
            raise AssertionError(("delivery", j, raw, expected))
    return r


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--shift", type=int, default=0)
    args = parser.parse_args()
    print("Verified starting prefixes", certificate())
    print("All eight rows", replay(ALL, 15, args.shift))
    for bit_value in (0, 1):
        print(f"X(0{bit_value})", pair(bit_value, args.shift))
