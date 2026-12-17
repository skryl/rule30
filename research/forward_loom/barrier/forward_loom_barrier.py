"""Exterior intervention tests for the physical weighted receiver."""

from argparse import ArgumentParser

from research.forward_loom.balance.forward_loom_balance import GAP, score, west
from research.forward_loom.scale.forward_loom_scale import MARK, install
from research.forward_loom.weave.forward_loom_weave import step


def replay(word, k, bit, pattern=0xD9E467103254BF8A, extra=12):
    """Overwrite the two exterior cells touching the light cone every tick."""
    if pattern < 0 or extra < 0:
        raise ValueError("negative pattern or duration")
    x, pin, phase, stop = install(word, k, bit)
    lo, depth = west(phase, stop, extra)
    x = (x << depth) | lo
    end = stop + depth - 64
    fence = pin + 591
    reports = []
    for t in range(end + 1):
        if (x >> (end - t)) & ((1 << 65) - 1) == MARK:
            reports.append(t)
        x = step(x)
        # Bit zero at the next tick represents physical site t + 1 - end - 64.
        cut = end + 64 + fence - (t + 1)
        pair = (pattern >> (2*(t % 32))) & 3
        x = (x & ((1 << cut) - 1)) | (pair << cut)
    h = score(word, bit)
    if h < k:
        crossing = stop + 2802 + 4203*(h-k)
        if crossing not in reports:
            raise AssertionError("missing early crossing")
    elif reports != ([stop + 2*GAP] if h > k else []):
        raise AssertionError("wrong late report history")
    return fence, stop, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("threshold", type=int)
    parser.add_argument("bit", type=int, choices=(0, 1))
    args = parser.parse_args()
    print(replay(args.word, args.threshold, args.bit))
