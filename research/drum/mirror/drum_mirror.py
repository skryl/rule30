"""Triple spacing on a common −18/39 lane using three runtime writes."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


PADS = {
    1: 0x2c02da83755c5f67ac91b2ce3bd97f7a9d7b21a0accf2f6ec897e1d0709a07d354ed197e33c872b6cb77fe21005975c2fa65e176e3385538868,
    3: 0x9d8cff0f53f43cea083c812993f27d802c3bb035396628582aa736a8e521d050f5038a794093e011f738021a2271e21dcfb1f2229cff072e25d82a899a7d7ddbc52dd8a88ab407,
    4: 0xefbfd8cc164b7035d74672066830c7c86904d9e8f31c33d7636636b6e1e1a697b5261328ced79be222a68f6733d16037a9b3eedc08f5b69bab273ce3209c1a68d0b3c6c4818d176f4a470441f2e7d,
}


def board(k, west="0", east="0"):
    stop = k+6
    width = 78*stop+1
    return Row(f"{PADS[k]:0{width}b}"[::-1], -1-57*stop, west, east)


def writes():
    return [(39*i+8, -1-18*i, 1) for i in range(3)]


def reads(k):
    return [(39*j, -1-18*j, 1) for j in (k, k+3, k+6)]


def replay(word, k, backend="auto", west="0", east="0"):
    """Use one row. Translate literal assignments into equivalent flips."""
    if len(binary(word)) != 3 or k not in PADS:
        raise ValueError("expected three bits and a supported delay")
    row = board(k, west, east)
    flips = []
    for loc, b in zip(writes(), word):
        _, (old,) = sample(row, [loc], backend, flips=flips)
        if old != b:
            flips.append(loc[:2])
    # All final readings and input checks come from this one trajectory.
    windows = sorted(writes()+reads(k))
    name, samples = sample(row, windows, backend, flips=flips)
    fields = dict(zip(windows, samples))
    before = "".join(fields[loc] for loc in writes())
    sent = "".join(str(int(fields[loc]) ^ int(loc[:2] in flips)) for loc in writes())
    received = "".join(fields[loc] for loc in reads(k))
    if sent != word or received != word:
        raise AssertionError((k, word, sent, received, flips))
    return name, before, sent, received, flips


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--lag", type=int, default=3, choices=PADS)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("write", writes())
    print("read ", reads(args.lag))
    print("backend, before, sent, received, flips")
    print(replay(args.word, args.lag, args.backend))
