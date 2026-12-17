"""A Braid scan whose own high decisions accelerate a physical pulse.

All raw words are packed with the westernmost site in the low bit.
The detector samples sites 0..9 at every tick of one ordinary orbit.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits import orbits
from research.quick_library.braid.quick_library_braid import TAGS, edge, initial, launch
from research.quick_library.pulse.quick_library_pulse import evolve
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row

DELAY = 0x252594B652D96525949652D94B6594B6594B65949652D94B65
MERGE = 0x949652594B6594B6594B652D94B65
CUE = 0x94B652D94B65
PULSE = 0xBC
MARKER = bits(PULSE, 10)
DELAY_LOSS = (0xF03CF879E70C0C0F0303C0F0000F03CF0000,
              0xF03CF879E79E79F9E7C3C0F3C0C0F0000)
MERGE_LOSS = 0xF03E1E79C30303C0F0000
CUE_LOSS = 0xF03E1C000


def view(raw, width, phase):
    return evolve(raw | (launch(0) << width), phase % 12) % (1 << width)


def crossing(raw, width, src, dst, ticks, loss):
    """Check every upper continuation with the specified prefix loss."""
    for t in range(12):
        z = view(raw, width, t)
        assert z & 3 == edge(t)
        assert evolve(z | (edge(t) << width), 1) % (1 << width) == view(raw, width, t+1)
    states = {view(raw, width, 11) | (src << width)}
    width += 10
    total = peak = 0
    for t in range(ticks):
        total += len(states)
        peak = max(peak, len(states))
        assert all(z & 3 == edge(t+11) for z in states)
        drop = 1 + ((loss >> t) & 1)
        keep = (1 << (width-drop)) - 1
        states = {evolve(z | (b << width), 1) & keep
                  for z in states for b in range(3-drop)}
        width -= drop
    assert width == 10 and states == {dst}
    return total, peak


def validate():
    sizes = [crossing(CUE, 48, PULSE, PULSE, 36, CUE_LOSS)]
    for a, tag in enumerate(TAGS):
        sizes.append(crossing(DELAY, 198, tag, tag, 144-12*a, DELAY_LOSS[a]))
        sizes.append(crossing(MERGE, 116, tag, PULSE, 84, MERGE_LOSS))
    return sum(n for n, _ in sizes), max(p for _, p in sizes)


@lru_cache(maxsize=16)
def wind(ticks):
    """Inverse image of an alternating half-line, using only the phase clock.

    Accumulate one whole time column at a time. Each column is a suffix
    XOR with the terminal bit as the initial accumulator.
    """
    a = sum((edge(t) & 1) << t for t in range(ticks))
    b = sum((edge(t) >> 1) << t for t in range(ticks))
    mask = (1 << ticks) - 1
    rail = []
    for i in range(5*ticks):
        z = a | b
        shift = 1
        while shift < ticks:
            z ^= z >> shift
            shift *= 2
        a, b = z ^ (mask if i % 2 == 0 else 0), a
        rail.append(str(a & 1))
    return "".join(reversed(rail))


def strip(a, pairs, delays):
    """From the merge tile eastward. Each loaded operand is one literal site."""
    record = bits(DELAY, 198)*delays
    return (bits(MERGE, 116) +
            "".join(record + bits(initial(p), 274) for p in reversed(pairs)) +
            bits(launch(a), 32))


def layout(a, pairs, threshold):
    n = len(pairs)
    if not 0 <= threshold <= n:
        raise ValueError("threshold must be between zero and the record count")
    lanes = 76*n + 10
    bottom = 13 + 60*threshold - 48*lanes
    return bottom, bits(CUE, 48)*lanes + strip(a, pairs, 5)


def row(a, pairs, threshold):
    bottom, data = layout(a, pairs, threshold)
    cap = wind(1-bottom)
    return Row(cap + data, bottom-len(cap), "10", "0")


def score(a, pairs):
    """A mathematical prediction, never called by layout or replay."""
    launch(a)
    total = 0
    for pair in pairs:
        initial(pair)
        a = int(pair[a])
        total += a
    return total


def first(a, pairs, threshold):
    """Replay the cone before the stop. At these ticks the cap is outside it."""
    bottom, data = layout(a, pairs, threshold)
    z = int(data[::-1], 2)
    for t in range(1-bottom):
        if (z >> (-bottom-t)) & 1023 == PULSE:
            return t
        z ^= (z >> 1) | (z >> 2)
    return None


def replay(a, pairs, threshold, *, backend="auto", extra=48):
    """Use the finite patch and both actual backgrounds through and past the stop."""
    if extra < 0:
        raise ValueError("negative extra ticks")
    seed = row(a, pairs, threshold)
    end = (1-seed.start)//6
    windows = [(t, 0, 10) for t in range(end+extra+1)]
    engine, actual = orbits.sample(seed, windows, backend)
    hit = next((t for t, text in enumerate(actual) if text == MARKER), None)
    if hit is None:
        assert all(text[0] == "1" for text in actual[end:])
    return engine, hit


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, choices=(0, 1))
    parser.add_argument("threshold", type=int)
    parser.add_argument("pairs", nargs="*", metavar="PAIR")
    args = parser.parse_args()
    engine, hit = replay(args.address, args.pairs, args.threshold)
    h = score(args.address, args.pairs)
    print(f"{engine}, {h} high decisions")
    print(f"first hit at tick {hit}" if hit is not None else "no hit through the stop")
