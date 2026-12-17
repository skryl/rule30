"""Check a scheduled weighted receiver with an arbitrary finite upper word.

The practical replay uses short ordinary preludes. The long cyclic Queue
strobe and its launch parse are proved symbolically in ForwardLoomEscortDuel.
"""

from argparse import ArgumentParser

from research.forward_loom.weave.forward_loom_weave import pair, step
from research.forward_loom.scale.forward_loom_scale import BACK, MARK, install

PATTERN = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7
REVERSE = bytes(int(f"{j:08b}"[::-1], 2) for j in range(256))


def inverse(x, width, upper):
    """Recover lower rays using earlier two-ray boundary values, latest first."""
    count = (width + 7) // 8
    pad = 8 * count - width
    data = bytearray((x << pad).to_bytes(count, "big").translate(REVERSE))
    for carry in upper:
        for j, v in enumerate(data):
            data[j], carry = BACK[carry][v]
    return int.from_bytes(data.translate(REVERSE), "big") >> pad


def target(i):
    if i < -9:
        return (PATTERN >> ((27 + i) % 143)) & 1
    return (4 >> (i + 9)) & 1


def setup(word, k, source, prelude=0, extra=12):
    if min(k, source, prelude, extra) < 0:
        raise ValueError("expected nonnegative parameters")
    panel, pin, phase, stop = install("01" * prelude + word, k + prelude, 0)
    depth = 64 + extra
    shield = sum(target(j - depth) << j for j in range(depth))
    stripe = inverse(shield, depth, (pair(phase + t) for t in reversed(range(stop))))
    width = stop + pin + depth
    y = (panel << depth) | stripe

    # The comparison field is pin-independent. The prelude needs only earlier
    # boundary pairs, never the eventual pin value or the comparison result.
    trace = []
    z = source
    for _ in range(prelude):
        trace.append(z & 3)
        z = step(z)
    patch = inverse(y, width, reversed(trace))
    return patch | (source << width), pin, stop, width


def replay(word, k, source, prelude=0, extra=12):
    x, pin, stop, width = setup(word, k, source, prelude, extra)
    end = prelude + stop + extra
    reports = []
    for t in range(end + 1):
        if (x >> (end - t)) & ((1 << 65) - 1) == MARK:
            reports.append(t)
        if t == prelude:
            contact = (x >> width) & 1
        x = step(x)
    # Score is computed only for validation after the direct run.
    s = contact
    score, base = prelude, 160326 * prelude
    for a in word:
        if a == "-":
            s ^= 1
            base += 954
        else:
            score += int(a) == s
            base += 80163
    predicted = prelude + 3887 + base + 4203 * score
    if any(t <= prelude for t in reports):
        raise AssertionError("premature marker")
    if score < k + prelude and predicted not in reports:
        raise AssertionError("missed crossing")
    if score >= k + prelude and reports:
        raise AssertionError("spurious alarm")
    return pin, contact, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("threshold", type=int)
    parser.add_argument("source", type=int)
    parser.add_argument("--prelude", type=int, default=0)
    args = parser.parse_args()
    print(replay(args.word, args.threshold, args.source, args.prelude))
