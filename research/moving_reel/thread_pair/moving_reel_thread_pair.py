"""Two independently circulating bits at successive Drum pins."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST, HEAD, EAST = 0x767cf7fff7, 0x372ac, 0x103000008
SLOTS = ((12, 0x84e), (11, 0x70e), (10, 0x2ce), (11, 0xe), (10, 0x20e))
TURN = ((0, 2), (2, 0), (1, 3), (3, 4), (2, 0))


def install(a, b, blocks):
    """Finite cone of the common western field and two literal inputs."""
    if a not in (0, 1) or b not in (0, 1) or blocks < 0:
        raise ValueError("use two bits and a nonnegative block count")
    q, e = WEST, EAST
    tail = bytearray(HEAD >> i & 1 for i in reversed(range(18)))
    for i in range(57*(blocks+2)):
        tail.append(q & 1)
        q, e = (q | e) ^ (q >> 1) ^ (tail[i] << 38), q
    raw = 0x1d12+64*a+4*b
    seed = "".join(str(v) for v in tail[::-1])+f"{raw:013b}"[::-1]
    return Row(seed, -1-len(tail), "0", "0")


def wire(s, j, i):
    """First lane of the pair. Add one to each index for the second lane."""
    if s <= 0 or j < 0 or not 0 <= i < 3:
        raise ValueError("use s > 0, j >= 0 and child 0..2")
    return 2*j, 2*(s+3*j+i)


class Reading(NamedTuple):
    backend: str
    pins: str
    taps: str
    duals: str
    records: tuple[int, ...]


def replay(a, b, blocks, backend="auto", *, edits=(), trace=False):
    """Each diagnostic edit flips only the specified late tap after reading it."""
    row = install(a, b, blocks)
    edits = set(edits)
    if any(not 0 <= k < blocks for k in edits):
        raise ValueError("all diagnostic taps must lie in the replay")
    changes = [(103+39*k, -44-18*k) for k in sorted(edits)]
    checks, pins, taps, duals, records = [], [], [], [], []
    state = a+2*b
    for n in range(blocks+2):
        t, x = 39*n, -18*n
        checks.append((t, x-19, 18, HEAD))
        if trace:
            checks.extend((t+i, x-20, 1, WEST >> i & 1) for i in range(39))
    for k in range(blocks+1):
        t, x = 78+39*k, -36-18*k
        size, val = SLOTS[state]
        assert (1 if state == 4 else state) == a+2*b
        checks.append((t, x-1, size, val))
        records.append(state)
        if k == blocks:
            break
        checks.extend([(t+17, x-8, 1, a), (t+24, x-7, 1, 1-a), (t+25, x-8, 1, a)])
        pins.append(str(a))
        duals.append(str(1-a))
        taps.append(str(a))
        state = TURN[state][int(k in edits)]
        a, b = b, a ^ int(k in edits)
    checks.sort()
    name, samples = sample(row, [item[:3] for item in checks], backend, flips=changes)
    for value, (t, x, w, expected) in zip(samples, checks):
        assert int(value[::-1], 2) == expected, (t, x, w, expected)
    return Reading(name, "".join(pins), "".join(taps), "".join(duals), tuple(records))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=("00", "01", "10", "11"))
    parser.add_argument("blocks", type=int)
    parser.add_argument("--edit", nargs="+", type=int, default=[])
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    print(replay(*map(int, args.bits), args.blocks, edits=args.edit, trace=args.trace))
