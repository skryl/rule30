"""Three simultaneously pending bits with passive copies at Drum coordinates."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST, HEAD, EAST = 0x2df3f5f3ff, 0x3ef8b, 0x1008000800
ENCODE = (5, 0, 3, 2, 4, 1, 7, 6)
CODES = (0x140a7bea7a8c2b, 0x69f0f497ef646, 0xf8fd6cfa4f646, 0x14d18b7429b646,
         0x1aa0fe289b646, 0x13bcabdf6ef646, 0x831e530fef646, 0x1aaa26aeab3c86)


def install(raw, blocks):
    """Cover the finite cone of a seed with three literal cells at −1, 2, 3."""
    if raw not in range(8) or blocks < 0:
        raise ValueError("use a three-bit word and a nonnegative block count")
    q, e = WEST, EAST
    tail = bytearray(HEAD >> i & 1 for i in reversed(range(18)))
    for i in range(57*(blocks+11)):
        tail.append(q & 1)
        q, e = (q | e) ^ (q >> 1) ^ (tail[i] << 38), q
    word = 0x10af86 + (raw & 1) + 4*(raw & 6)
    seed = "".join(str(v) for v in tail[::-1])+f"{word:021b}"[::-1]
    return Row(seed, -1-len(tail), "0", "0")


class Reading(NamedTuple):
    backend: str
    pins: str
    taps: str
    duals: str
    records: tuple[int, ...]


def replay(a, b, c, blocks, backend="auto", *, edit=None, trace=False):
    """Read three logical bits, optionally flipping one late copy after sampling."""
    if any(v not in (0, 1) for v in (a, b, c)):
        raise ValueError("use three bits")
    state = a+2*b+4*c
    row = install(ENCODE.index(state), blocks)
    changes = []
    if edit is not None:
        if not 0 <= edit < blocks:
            raise ValueError("the diagnostic tap must lie in the replay")
        changes.append((394+39*edit, -134-18*edit))
    checks, pins, taps, duals, records = [], [], [], [], []
    for n in range(blocks+10):
        t, x = 39*n, -18*n
        checks.append((t, x-19, 18, HEAD))
        if trace:
            checks.extend((t+i, x-20, 1, WEST >> i & 1) for i in range(39))
    for k in range(blocks+2):
        t, x = 351+39*k, -162-18*k
        w = 53 if edit is None or k <= edit+1 else 46
        checks.append((t, x-1, w, CODES[state] % (1 << w)))
        records.append(state)
        if k < blocks:
            u = state & 1
            checks.append((t+35, x+28, 1, u))
            pins.append(str(u))
            if edit is None or k <= edit:
                checks.extend([(t+42, x+29, 1, 1-u), (t+43, x+28, 1, u)])
                duals.append(str(1-u))
                taps.append(str(u))
        state = (state >> 1) | ((state & 1) << 2)
    checks.sort()
    name, samples = sample(row, [item[:3] for item in checks], backend, flips=changes)
    for value, (t, x, w, expected) in zip(samples, checks):
        assert int(value[::-1], 2) == expected, (t, x, w, expected)
    return Reading(name, "".join(pins), "".join(taps), "".join(duals), tuple(records))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=tuple(f"{i:03b}" for i in range(8)))
    parser.add_argument("blocks", type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    print(replay(*map(int, args.bits), args.blocks, edit=args.edit, trace=args.trace))
