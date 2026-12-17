"""Check the two-cycle interrupt bit along an uninterrupted repair train."""
from research.canal.climb.canal_climb import medium, mount
from research.coupler.interrupt.coupler_interrupt import HEADER, pull
from research.general.orbits.orbits import sample

WIDTHS = (585, 584, 578, 574, 570, 566, 556, 556, 552, 552, 548, 545, 540,
          536, 533, 527, 513, 510, 506, 501, 484, 480, 480, 474, 459, 442,
          438, 435, 425, 424, 424, 413, 410, 405, 404, 400, 392, 387, 382,
          373, 368, 356, 355, 355, 347, 344, 336, 335, 299, 290, 282, 274,
          270, 256, 245, 220, 212, 207, 186, 152, 144, 138, 133, 126, 108)


def frames():
    """After pulling back 48 ticks, preserve the bit at site 231."""
    words = [(medium(492, 64) | HEADER << 492, 0)]
    yield WIDTHS[0], words
    for t, size in enumerate(WIDTHS[1:], 1):
        states = set()
        for word, tag in words:
            for z in range(4):
                prev = (pull(word, WIDTHS[t-1], z) >> 1) % (1 << size)
                color = (prev >> 230 & 1) if t == 48 else tag
                states.add((prev, color))
        words = sorted(states)
        yield size, words


def pack(values, stride):
    return sum(value << (stride*i) for i, value in enumerate(values))


def blocks():
    rows = list(frames())
    for t, (m, words) in enumerate(rows):
        base = words[0][0]
        change = 0
        for w, _ in words:
            change |= w ^ base
        fixed = (change & -change).bit_length()-1 if change else m
        base %= 1 << fixed
        tails = pack((w >> fixed for w, _ in words), m-fixed)
        tags = pack((f for _, f in words), 1)
        if t == 64:
            yield m, len(words), fixed, base, tails, tags, 0, 0, 0
            continue
        hints, lows = [], set()
        n, vals = rows[t+1]
        indices = {k: i for i, k in enumerate(vals)}
        for w, tag in words:
            for z in range(4):
                y = pull(w, m, z)
                lows.add(y & 1)
                x = (y >> 1) % (1 << n)
                color = (x >> 230 & 1) if t == 47 else tag
                hints.append((y >> (n+1))*len(vals)+indices[x, color])
        assert len(lows) == 1
        stride = max(hints).bit_length()
        yield m, len(words), fixed, base, tails, tags, lows.pop(), stride, pack(hints, stride)


def emit():
    print("def propagation : Nat → Strip")
    for t, (m, k, f, b, z, tags, low, stride, hints) in enumerate(blocks()):
        q = t if t < 64 else "_"
        print(f"  | {q} => ⟨{m},{k},{f},{b:#x},")
        print(f"    {z:#x},{tags:#x},{low},{stride},")
        print(f"    {hints:#x}⟩")


def replay(n, east, backend="auto"):
    """Collect actual bits while at least two cycles remain."""
    row = mount(n, east)
    mode, values = sample(row, [(16*k, 123*k+108, 15) for k in range(n-1)], backend)
    if any(w[0] == w[-1] for w in values):
        raise AssertionError("invalid complement")
    bits = "".join(w[0] for w in values)
    if any(bits[i] == bits[i+1] for i in range(n-3)):
        raise AssertionError("parity failed")
    return mode, bits


if __name__ == "__main__":
    emit()
