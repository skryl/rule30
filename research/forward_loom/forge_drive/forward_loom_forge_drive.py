"""Forge Drive. Check ordinary Rule 30 at the input and output of every
selected station on all ticks. Independently step the cyclic tag queue.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.forge.forward_loom_forge import ALARM, PERIOD, TABLE, commands, packed

VALID = 343  # low site first 111010101


class Pair(NamedTuple):
    tick: int
    site: int
    record: int
    step: int
    packet: str
    queue: str


def observe(panel):
    """Local words only. Bit zero of panel is 10 cells left of the port."""
    high = panel & 2047 == ALARM
    low = (panel >> 74) & 511 == VALID
    if not (low or high):
        return "", ""
    assert not (low and high)
    r = 10 if high else 74
    old = str((panel >> (r-2)) & 1)
    new = str((panel >> (r-1 if high else r-2)) & 1)
    last = str((panel >> r) & 1)
    return old+last, new+last


def check(bits, sweeps):
    if not all(b in "01" for b in bits) or "1" in bits[::2]:
        raise ValueError("Drive requires a binary input with no first-pass 11 write")
    if sweeps < 1 or (len(bits) % 2 and sweeps != 1):
        raise ValueError("choose one generated sweep for odd length, one or more for even")


def replay(bits, sweeps=1):
    """Return every occupied outlet and verify the entire readout."""
    check(bits, sweeps)
    n = len(bits)
    end = PERIOD*((sweeps+1)*n+1)
    lo = -PERIOD*n-61-end
    hi = PERIOD*(sweeps*n)+72+end
    x = packed(bits, lo, hi)
    mask = (1 << (hi-lo+1))-1

    def scan(q):
        return observe(x >> (q-10-lo))

    tape = "".join(commands(bits, n))
    age = n
    found = []
    for t in range(end+1):
        k, phase = divmod(t, PERIOD)
        for j in range(sweeps):
            center = PERIOD*j*n
            i = k-(j+1)*n
            live = 0 <= i < n and bits[i] == "1"
            incoming, _ = scan(center-51)
            prior, fresh = scan(center)
            assert bool(incoming) == (phase == 16 and live)
            assert bool(fresh) == (phase == 67 and live)
            if live and phase == 16:
                assert incoming == "01"
            if live and phase == 66:
                r = center+(0 if n % 2 else 64)-1
                assert (x >> (r-lo)) & 7 == 1
            if phase != 67 or not (0 <= i < n):
                continue
            slots = [scan(center+PERIOD*(i-a)) for a in range(n)]
            old = "".join(z[0] for z in slots[i+1:])
            new = "".join(z[1] for z in slots[:i])
            assert tape == prior+old+new
            if live:
                assert prior == "01" and tape[:2] == "01"
                assert fresh == TABLE[(age+1) % 2]
                tape = tape[2:]+fresh
                age += 2
                found.append(Pair(t, center, i, age-1, fresh, tape))
            assert tape == old+new+fresh
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    return found


def veto(bits, i, sweep=0, beat=0):
    """Compare one physical edit to the full evolved counterfactual at
    that date. The comparison discards both artificial cone boundaries.
    """
    check(bits, sweep+1)
    if not 0 <= i < len(bits) or bits[i] != "1" or beat not in range(4):
        raise ValueError("choose an occupied record and a beat from 0 to 3")
    n = len(bits)
    t = PERIOD*((sweep+1)*n+i)+16+17*beat
    r = PERIOD*sweep*n+(0 if n % 2 else 64)-51+17*beat
    lo = -PERIOD*n-61-t
    hi = PERIOD*((sweep+1)*n)+72+t
    x = packed(bits, lo, hi)
    y = packed(bits[:i]+"0"+bits[i+1:], lo, hi)
    mask = (1 << (hi-lo+1))-1
    for _ in range(t):
        x = ((x << 1) ^ (x | (x >> 1))) & mask
        y = ((y << 1) ^ (y | (y >> 1))) & mask
    interior = ((1 << (hi-lo+1-2*t))-1) << t
    assert (x >> (r-lo)) & 1
    assert (x ^ y) & interior == 1 << (r-lo)
    return t, r


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="010100")
    parser.add_argument("--sweeps", type=int, default=1)
    args = parser.parse_args()
    result = replay(args.bits, args.sweeps)
    print("  tick    port   slot    step   write   tape after")
    for row in result:
        print(f"{row.tick:6d}  {row.site:6d}  {row.record:5d}  "
              f"{row.step:6d}   {row.packet:>5}   {row.queue}")
    if not result:
        print("No occupied slots in this replay.")
