"""Generate a Track substitution from single pulses at a fixed site."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.moving_reel.ballot.moving_reel_ballot import boundary, locked
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def deck(register):
    """Build all candidate blocks directly from the original register."""
    n = len(binary(register))
    blocks = []
    for i in range(max(1, n.bit_length())):
        if n >> i & 1:
            stride = 2 << i
            blocks.append(register[stride::2*stride] + "!" + register[::2*stride])
        else:
            blocks.append("0")
    return "".join(blocks)


def duration(symbols):
    return 11*symbols.count("0")+143*(len(symbols)-symbols.count("0"))


def encode(symbols, *, bound=None):
    """Sparse physical input. A one inserts one cold pulse. A zero waits eleven ticks."""
    if set(symbols)-set("01!"):
        raise ValueError("expected binary letters or a test marker")
    lo = -40-4576*bound if bound is not None else -600-duration(symbols)
    wall = bytes(bit(246+j) for j in range(lo, 6))
    data = bytearray(wall)
    for letter in symbols[::-1]:
        ticks = 11 if letter == "0" else 143
        top = 16 if letter == "1" else 6
        if letter == "1":
            pair = tuple(x >> 314 for x in pair_history(457))
        elif letter == "!":
            pair, check = locked()
        else:
            pair = boundary(ticks, 6)
        inv = Inverse(ticks, *pair)
        old = bytes(data)
        for j in range(top-ticks-2, lo-1, -1):
            k = j+ticks
            data[j-lo] = inv.column(old[k-lo] if k <= 5 else 42 >> (k-6) & 1)
        data[top-ticks-1-lo] = pair[0] & 1
        data[top-ticks-lo] = pair[1] & 1
        for j in range(top-ticks+1, 6):
            data[j-lo] = check[j] if letter == "!" else wall[j-lo]
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, left, right)


PROGRAM = "1011001110000"


def output(row, start, count, backend):
    if not count:
        return ""
    return "".join(sample(row, [(start+11*i, -127, 1) for i in range(count)], backend)[1])


@dataclass(frozen=True)
class Result:
    backend: str
    first: int | None
    true_half: str
    output: str
    even_image: str | None


def replay(register, backend="auto", *, full=False):
    if not register:
        raise ValueError("need a nonempty launch")
    symbols = deck(register)
    n = len(register)
    row = encode(symbols, bound=n+3*n.bit_length() if full else None)
    name, hit = first(row, "0011", duration(symbols)+163, backend, site=-2)
    # Independent literal eight-phase run after the physical detector has run.
    machine = track(PROGRAM)
    phase, word, clock = 0, register, -11
    while not phase:
        phase, word = machine.replay(phase, word)
        clock += 11
    expected = machine.replay(phase, word)[1]
    data = output(row, clock, len(expected), backend)
    at = clock+11*len(expected)
    if expected != data or hit != (None if "1" in data else at+163):
        raise AssertionError((register, word, data, expected, hit))
    even = None
    if hit is None:
        encoded = "".join(PROGRAM if c == "1" else "0" for c in word[::2])
        even = output(row, at+143, len(encoded), backend)
        if even != encoded:
            raise AssertionError((word, even, encoded))
    return Result(name, hit, word, data, even)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("register")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.register, args.backend, full=args.full))
