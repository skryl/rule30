"""A stationary Rule 30 half-adder that reuses its sum every 96 ticks."""

from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import _inverse

REGISTER = -19
OPERAND = -39
CARRY = -8
PERIOD = 96
WORD = "0110101"
INITIAL = (0xd950cf, 0xc15557)

# Each instruction uses just the zero branch of each transition.
# The pair consists of the current pressure and the NEXT 24-site word.
# Low bits in the word denote the most western sites.
DECK = (
    (
        (0xeeeeeeeeeee3, 0xaaaaa0),
        (0xcee0cee0cee0, 0x8d4db1),
        (0xbbbbbbbbeeef, 0x9faaaa),
        (0xeeeeeeeeeeee, 0xd950cf),
    ),
    (
        (0xeeeeeeeeeee3, 0xaaa165),
        (0xfb00cceeeefb, 0xaa5eb6),
        (0xf8f83ec3303e, 0x8d59f4),
        (0xccfbbb8f8ccc, 0x235557),
    ),
)


def _bits(word):
    return f"{word:024b}"[::-1]


def _clock(code):
    return "".join(str(code >> (2*t) & 3) for t in range(24))


def stock(ops, *, closed=False):
    """Compile the western input, independent of the initial register.

    Only an exact finite prefix is needed to see the run through the last
    operation. Closed installations keep 384 cells per operation, with a
    common checkerboard west and silent detectors after termination.
    """
    data = ""
    for op in reversed(binary(ops)):
        for code, word in reversed(DECK[int(op)]):
            target = data+_bits(word)
            if closed:
                # The target begins at an odd site. Include the next even
                # site to align the alternating background of _inverse.
                data = _inverse("1"+target, 24, _clock(code))[1:]
            else:
                data = _inverse(target, 24, _clock(code))[-len(target):]
    return data


def install(ops, state=0, *, east="0", closed=False):
    if state not in (0, 1):
        raise ValueError("initial register must be a bit")
    patch = stock(ops, closed=closed)+_bits(INITIAL[state])
    return Row(patch, 1-len(patch), left="10" if closed else "0", right=east)


@dataclass(frozen=True)
class Result:
    engine: str
    register: str
    operands: str
    carries: str
    reports: tuple[int, ...]


def replay(ops, state=0, *, east="0", backend="auto", flip=None):
    """Sample the actual stationary cells and check the alarm on every tick.

    flip=(tick, site) applies one optional physical diagnostic change after
    that tick's observations. Only the exact measured columns are returned.
    """
    row = install(ops, state, east=east)
    end = PERIOD*len(ops)
    reads = [(t, REGISTER, len(WORD)) for t in range(end+1)]
    reads.extend((t, OPERAND, 1) for t in range(0, end, PERIOD))
    reads.extend((t, CARRY, 1) for t in range(PERIOD, end+1, PERIOD))
    reads.sort()
    engine, raw = sample(row, reads, backend, flip=flip)
    states, inputs, carries, hits = [], [], [], []
    for (tick, site, _), bits in zip(reads, raw):
        if site == OPERAND:
            inputs.append(bits)
        elif site == CARRY:
            carries.append(bits)
        else:
            if tick % PERIOD == 0:
                states.append(bits[0])
            if bits == WORD:
                hits.append(tick)
    return Result(engine, "".join(states), "".join(inputs), "".join(carries), tuple(hits))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("ops", help="sequence of bits to add")
    cli.add_argument("--state", choices=(0, 1), type=int, default=0)
    cli.add_argument("--east", default="0")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    print(replay(args.ops, args.state, east=args.east, flip=args.flip))
