"""A 9,432-tick command selects one of two generators of S5 via two raw cells."""

from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

HEAD = "2123122113314111141111111000000111110011"
FOOT = "212110114121121212112"
# Entries 3 and 9 in step 0 carry 1 and 0 respectively.
PROGRAM = "1X1BXZX00AX"
TILES = {"X": prime.X, "Z": prime.Y[:-len(prime.X)],
         "0": HEAD + "2" + FOOT, "1": HEAD + "01" + FOOT}
UPDATE = ((2, 1, 3, 4, 0), (2, 0, 3, 1, 4))
WIDTH = 13472
TICKS = 9432
PINS = (4801, 12201)


def word(bit):
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    script = PROGRAM.replace("A", str(int(bit))).replace("B", str(int(not bit)))
    return "".join(TILES[c] for c in script)


def _shift(width, raw, first):
    _, rotated = prime._feed(width, raw, first)
    return f"{rotated:0{width}b}"[::-1]


START = _shift(36, 0xF40D00000, (0, 0))
PHASE = tuple(_shift(width, raw, (2, 0)) for width, raw in prime.FIELDS)
BLOCKS = tuple("".join(PHASE[int(t)] for t in word(b)) for b in range(2))


def install(data):
    """Literal concatenation. No orbit, logical evaluation or permutation lookup."""
    if set(data) - set("01"):
        raise ValueError("expected a binary word")
    tape = START + "".join(BLOCKS[int(b)] for b in data)
    return Row(tape[::-1], 1-len(tape))


def replay(data, backend="auto"):
    """Return a raw trace at every register arrival, including the initial marker."""
    return trace(install(data), len(data), WIDTH, TICKS, backend)


def trace(row, commands, width, ticks, backend="auto"):
    """Read the common five-marker format for aligned command strings."""
    length = max(map(len, prime.PATTERNS))
    windows = []
    for j in range(commands + 1):
        ray = 35 + width*j
        tick = 10 + ticks*j
        windows.extend((tick+t, tick+t-ray, 2) for t in range(length))
    used, cells = sample(row, windows, backend)
    trits = "".join("2" if pair[0] == "1" else pair[1] for pair in cells)
    states = []
    for j in range(commands+1):
        marker = trits[length*j:length*(j+1)]
        matches = [i for i, target in enumerate(prime.PATTERNS) if marker.startswith(target)]
        if len(matches) != 1:
            raise AssertionError((j, marker))
        states.append(matches[0])
    return used, tuple(states), int(cells[-length+2][0])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    used, states, answer = replay(args.bits, args.backend)
    print(used, "states", states, "raw", answer, "at tick", 12+TICKS*len(args.bits),
          "site", -23-4040*len(args.bits))


if __name__ == "__main__":
    main()
