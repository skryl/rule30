"""Check three simultaneous literal copies and a change of the live word."""
import argparse

from research.general.counter.fanout import code
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def example(old, live=None, backend="auto"):
    """Both inputs are one-bit messages. None requests the ordinary orbit."""
    table = code(1)
    seed = table.encode(old)
    assert table.width == 4 and table.period == 2
    # The first return takes only four ticks for these two encodings.
    # The complete potentially nonzero interval at this point is [-4,8).
    _, (before,) = sample(seed, [(4, -4, 12)], backend)
    assert before[:4] == before[-4:] == seed.data
    if live is None:
        live = old
        row = seed
        start, checkpoint = 0, 68
    else:
        # Replace the live payload only, leaving the old payload and gap.
        data = table.encode(live).data+before[4:]
        row = Row(data, -4)
        start, checkpoint = 4, 4+(1 << 16)
    locations = [checkpoint-2*t for t in (0, 4, checkpoint)]
    t = checkpoint-start
    windows = [(t, j, 4) for j in locations]
    # Observe both later slots during one full counter cycle.
    windows += [(t+a, j-a, 4) for a in (1, 2) for j in locations[1:]]
    _, samples = sample(row, windows, backend)
    assert samples[:3] == [table.encode(w).data for w in (old, live, live)]
    assert samples[3:5] == [table.encode(str(1-int(live))).data]*2
    assert samples[5:] == samples[1:3]
    return checkpoint, list(zip(locations, samples[:3]))


def short_periods():
    """Check the two shorter waits against every one-bit seed."""
    table = code(1)
    for seed in table.seeds.values():
        for t, p in ((0, 4), (4, 64)):
            initial = seed << (3*t)
            x = initial
            for _ in range(p):
                x ^= (x >> 1) | (x >> 2)
            assert x == initial and p % table.period == 0 and 2*p > table.width+t


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=["0", "1"])
    parser.add_argument("--change", choices=["0", "1"])
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "python", "scalar", "avx2", "avx512"])
    args = parser.parse_args()
    short_periods()
    checkpoint, entries = example(args.word, args.change, args.backend)
    print("    tick      site  raw   bit")
    for j, data in entries:
        print(f"{checkpoint:8d}  {j:8d}  {data}  {data[-1]:>3}")
