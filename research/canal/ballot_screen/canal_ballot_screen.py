"""Projections and arbitrary boundary inputs for the positive Canal Ballot sender."""
from argparse import ArgumentParser
from dataclasses import dataclass
from random import Random

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, _early, encode, when
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, tick


# Low bit at station + 1. Entries are (tick, width, word).
STAGES = (
    (0, 85, 0x17825883F2E863E6E22F16),
    (63, 67, 0x5E1EE713F683F2B4D),
    (86, 56, 0x8AC8DE7EDE719C),
    (120, 44, 0x1FB415BDEE6),
    (221, 16, PACKET),
)
COUNTERS = (
    (0, 84, 0x7825883F2E863E6E22F16, 334),
    (63, 66, 0x1E1EE713F683F2B4D, 219),
    (86, 55, 0xAC8DE7EDE719C, 230),
    (120, 42, 0x25FB415BDEE6, 188),
)
SPLIT = 0x3D9FB415BDEE6


def project(start, end):
    """Verify the projected eastern edge by branching on both possible fresh bits."""
    t, width, z = start
    finish, size, target = end
    possible = {z}
    peak = 1
    for i in range(t, finish):
        clock = (CLOCK >> ((11+i) % 13)) & 1
        if not clock and any(x & 1 for x in possible):
            raise AssertionError("premature hit")
        successors = {tick(x | a << width, clock) for x in possible for a in (0, 1)}
        low = width-6
        if len({x % (1 << low) for x in successors}) > 1:
            width -= 1
        possible = {x % (1 << width) for x in successors}
        if len({x % (1 << (width-6)) for x in possible}) != 1:
            raise AssertionError("invalid projection")
        peak = max(peak, len(possible))
    if width < size or {x % (1 << size) for x in possible} != {target}:
        raise AssertionError("unforced result")
    return peak


def crossing():
    low = sum((COLUMNS[40-i] >> 11 & 1) << i for i in range(41))
    return project((1, 57, low | PACKET << 41), (130, 16, PACKET))


def _locked(phase, word, delay):
    for i in range(delay):
        c = CLOCK >> ((phase+i) % 13) & 1
        if not c and word & 1:
            raise AssertionError("hit before lock")
        word = tick(word, c)
    possible = SAFE
    for k in range((phase+delay) % 13):
        possible = {tick(x | b << 11, CLOCK >> k & 1) % 2048
                    for x in possible for b in (0, 1)}
    if word % 2048 not in possible:
        raise AssertionError("no lock")


def sharp():
    for (t, k, z, delay), (s, _, goal) in zip(COUNTERS, STAGES):
        assert s == t and z % (1 << k) == goal % (1 << k)
        _locked(11+t, z, delay)
    # A first local contact with no delivery to the next station.
    assert SPLIT % (1 << 43) == STAGES[3][2]
    word = SPLIT
    for i in range(101):
        c = CLOCK >> ((131+i) % 13) & 1
        assert c or not word & 1
        word = tick(word, c)
    assert word % 65536 == 0xF6FB
    low = sum((COLUMNS[40-i] >> (131 % 13) & 1) << i for i in range(41))
    _locked(132, low | SPLIT << 41, 273)


def boundary(distance, t):
    """Last site whose next value is required to follow Rule 30."""
    d = 533*distance
    for s, w, _ in reversed(STAGES):
        if t >= s:
            return d+w-(41*((t-s)//129) if s == 221 else 0)
    raise ValueError("negative time")


@dataclass(frozen=True)
class Trial:
    words: tuple[str, ...]
    relays: int
    alarm: int


def replay(distance=0, seed=0):
    """Run a light cone with a new bit supplied east of its protected part every tick."""
    row = encode("11", distance)
    rng = Random(seed)
    d = 533*distance
    end = when(11, distance)
    lo = -end-20
    hi = boundary(distance, 0)
    z = sum(row[j] << (j-lo) for j in range(lo, hi+1))
    words = []
    relays = 0
    column = []
    for t in range(end+1):
        def site(j):
            if not lo+t <= j <= hi:
                raise AssertionError("outside the exact cone")
            return str((z >> (j-lo)) & 1)

        column.append(site(-3))
        if t < 8:
            words.append(_early(t, "".join(site(d+j) for j in range(50, 60))))
        elif t == 63:
            words.append((site(d+49) if site(d+50) == "1" else "")+site(d+47))
        elif t == 86:
            words.append((site(d+43) if site(d+44) == "0" else "")+site(d+40))
        elif t == end-1:
            words.append(site(-2))
        elif t == end:
            words.append(site(-7) if site(-3) == "0" else "")
            break
        if t >= 221 and (t-221) % 129 == 0:
            j = d-41*((t-221)//129)
            assert site(j) == "0" and (z >> (j+1-lo)) & 65535 == PACKET
            relays += 1
        # The preceding step may have protected a wider interval.
        z |= rng.getrandbits(1) << (hi+1-lo)
        hi = boundary(distance, t)
        z = ((z << 1) ^ (z | (z >> 1))) & ((1 << (hi+1-lo))-1)
    assert words == [w for _, w in PROGRAM.states("111", 11)]
    assert relays == 13*distance+1
    alarm = "".join(column).find("1001")+3
    assert alarm == end
    return Trial(tuple(words), relays, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    peaks = [project(x, y) for x, y in zip(STAGES, STAGES[1:])]
    print("Maximum states per aperture", peaks, "per relay", crossing())
    sharp()
    print(replay(args.distance, args.seed))
