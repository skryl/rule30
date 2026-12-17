"""A stationary weighted comparison with a literal input pin."""

from argparse import ArgumentParser

from research.forward_loom.weave.forward_loom_weave import BLOCK, COMMAND, PAD, field, pair, step

MARK = 0x146D26657D986D44


def _back(value, carry):
    result = 0
    for i in range(8):
        bit = ((value >> i) & 1) ^ bool(carry)
        result |= bit << i
        carry = ((carry << 1) | bit) & 3
    return result, carry


BACK = [[_back(v, carry) for v in range(256)] for carry in range(4)]


def west(ticks, phase, length):
    """Exact part of the inverse stripe needed by this run."""
    data = bytearray([0xAA] * ((length + 7) // 8))
    for t in reversed(range(ticks)):
        carry = pair(phase + t)
        for i, value in enumerate(data):
            data[i], carry = BACK[carry][value]
    return int("".join(f"{z:08b}"[::-1] for z in data)[:length], 2)


def install(word, k, bit, high=0):
    if k < 0 or bit not in (0, 1) or high < 0 or set(word) - set(COMMAND):
        raise ValueError("expected a nonnegative threshold, one bit and a 0/1/- script")
    pattern = "".join(COMMAND[a] * (1 if a == "-" else 27) for a in word)
    blocks = pattern + "E" + "M" * (3 * k)
    base = sum(954 if a == "-" else 2969 * 27 for a in word)
    cutoff = 1085 + base + 4203 * k
    x = PAD | (bit << 957) | (high << 958)
    phase, width = 17, 0
    for b in blocks:
        n, delta, _ = BLOCK[b]
        x = (x << n) | field(b, phase)
        width += n
        phase = (phase + delta) % 34
    return x, width - cutoff + 957, phase, cutoff


def replay(word, k, bit, high=0, extra=12):
    if extra < 0:
        raise ValueError("negative extra duration")
    x, pin, phase, cutoff = install(word, k, bit, high)
    depth = 64 + extra
    x = (x << depth) | west(cutoff, phase, depth)
    reports = []
    for t in range(cutoff + extra + 1):
        if (x >> (cutoff + extra - t)) & ((1 << 65) - 1) == MARK:
            reports.append(t)
        x = step(x)
    # The score is used only to check the observed history.
    score = base = 0
    for a in word:
        if a == "-":
            bit ^= 1
            base += 954
        else:
            score += int(a) == bit
            base += 2969 * 27
    predicted = 3887 + base + 4203 * score
    if score < k and predicted not in reports:
        raise AssertionError("missed the expected crossing")
    if score >= k and reports:
        raise AssertionError("spurious alarm")
    return pin, cutoff, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("threshold", type=int)
    parser.add_argument("bit", type=int, choices=(0, 1))
    args = parser.parse_args()
    print(replay(args.word, args.threshold, args.bit))
