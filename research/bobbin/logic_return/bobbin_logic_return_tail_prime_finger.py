"""A 6,780-tick command selects one of two generators of S5 via one unsigned cell."""

from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_switch as switch
from research.general.rule30.rule30 import Row

HEAD = "212312044121112212110000111"
FOOT = "2112221212110114121121212112"
DIRECT = (HEAD + "01" + FOOT, HEAD + "2" + FOOT)
UPDATE = ((1, 2, 4, 0, 3), (1, 2, 4, 3, 0))
WIDTH = 9586
TICKS = 6780
PIN = 6555


def word(bit):
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    return (prime.X*3 + switch.TILES["0"] + prime.X + DIRECT[1]
            + DIRECT[int(bit)] + prime.X + switch.TILES["1"])


START, PHASE = switch.START, switch.PHASE
BLOCKS = tuple("".join(PHASE[int(t)] for t in word(b)) for b in range(2))


def install(data):
    """Literal concatenation. No orbit, logical evaluation or permutation lookup."""
    if set(data) - set("01"):
        raise ValueError("expected a binary word")
    tape = START + "".join(BLOCKS[int(b)] for b in data)
    return Row(tape[::-1], 1-len(tape))


def replay(data, backend="auto"):
    """Return a raw trace at every register arrival, including the initial marker."""
    return switch.trace(install(data), len(data), WIDTH, TICKS, backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    used, states, answer = replay(args.bits, args.backend)
    print(used, "states", states, "raw", answer, "at tick", 12+TICKS*len(args.bits),
          "site", -23-2806*len(args.bits))


if __name__ == "__main__":
    main()
