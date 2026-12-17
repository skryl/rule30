"""Replay the outbound bit, its return, and the stationary alarm in Rule 30."""
import argparse
import random

from research.general.packets.relay import packed
from research.general.trit_latch.trit_latch import previous, temporal_columns

PATTERN = "1100110000101011"


def controller(width, k, m):
    """Inverse-compile the control material, with its nearest site at bit zero."""
    n = (width + 7) // 8
    width = n*8
    mask = (1 << width) - 1
    first, period = temporal_columns()
    left = packed((first + period * (1 + width // 816))[:width])

    def emit(y, ticks, command, response):
        for t in reversed(range(ticks)):
            state = (command >> t & 1) + 2*(response >> t & 1)
            raw = previous(y.to_bytes(n, "little"), state)
            y = (2*int.from_bytes(raw, "little") + (state & 1)) & mask
        return y

    for _ in range(m):
        left = emit(left, 10, 817, 142)
        left = (left << 6 | 15) & mask
    left = emit(left, 14, 12375, 8080)
    left = (left << 8 | 92) & mask
    left = emit(left, 6, 29, 0)
    for _ in range(k):
        assert left & 1
        left = emit(left >> 1, 10, 509, 0)
    return left


def replay(n, periods=3, noise=None):
    k = 6*n + 10
    m = 180*n + 379
    turn = 10*k
    start = turn + 20
    finish = start + 10*m
    j = 6*m + 8 - k
    end = finish + 17*periods
    offset = end + 14
    width = j + offset + 1
    # Compute just the part of the controller needed by the causal cone.
    left = controller(width, k, m) & ((1 << width) - 1)
    common = int(format(left, f"0{width}b")[::-1], 2)
    alarm = packed(PATTERN)
    out = {"input_site": j+3, "turn_site": j+k, "turn_tick": turn,
           "return_tick": 70*n + 120, "first_report": finish,
           "patch_cells": 3184+1446*m+1439*k+13}
    if noise is not None:
        rng = random.Random(noise)
    for b in (0, 1):
        x = common | (4521 + 4*b) << width
        if noise is not None:
            x |= rng.getrandbits(end + 1) << (width + 13)
        assert x >> (offset + j + 3) & 1 == b
        hits = []
        for t in range(end+1):
            if t < turn and t % 10 == 2:
                assert x >> (offset-t+j+t//10+1) & 1 == 1-b
            if start <= t <= finish and t % 10 == 0:
                i = (t-start)//10
                assert x >> (offset-t+6*(m-i)+1) & 1 == b
            if t == 70*n + 120:
                assert x >> (offset-t+j+3) & 1 == b
            if x >> (offset-t-14) & 65535 == alarm:
                hits.append(t)
            x ^= (x >> 1) | (x >> 2)
        expected = list(range(finish, end+1, 17)) if b else []
        assert hits == expected, (b, hits, expected)
        out[f"hits_{b}"] = hits
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--periods", type=int, default=3)
    parser.add_argument("--noise", type=int, help="randomize right exteriors with this seed")
    args = parser.parse_args()
    if min(args.n, args.periods) < 0:
        parser.error("n and periods must be nonnegative")
    print(replay(args.n, args.periods, args.noise))


if __name__ == "__main__":
    main()
