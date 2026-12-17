"""Memory lower bounds for predicting site one from site zero.

The physical rows in the delay experiment share an eastern half-line.
The Queue test counts memories on ordinary, unedited inputs. The moving
pair experiment gives a finite-width lower bound via Bank.Cost.pair.
"""

from argparse import ArgumentParser
from itertools import product

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program, Row
from research.track_quorum.bank.track_quorum_bank import flux, initial, orbit, update


def load(east, hidden, continuation):
    """Set distinct descending rays with one initial western bit each.

    The bit at depth d controls the sample at time t, site t - d.
    T is the hidden width. In order of depth the requested cells are
    (T,T), (T,T-1), ..., (T,1), (T,0), (T+1,0), ...
    """
    bits = list(hidden) + list(continuation)
    if east < 0 or any(bit not in (0, 1) for bit in bits):
        raise ValueError("nonnegative eastern bits and binary samples required")
    ticks = len(hidden)
    row = east << 1
    for d, want in enumerate([*reversed(hidden), *continuation]):
        if d:
            row <<= 1
        x = row
        for _ in range(max(d, ticks)):
            x = flux(x)
        row |= (x & 1) ^ want
    return Row(f"{row:0{max(1, len(bits))}b}"[::-1], 1 - max(1, len(bits)))


def pulse(east, ticks, delay, lag=0):
    if not 0 <= delay <= ticks or lag < 0:
        raise ValueError("require 0 <= delay <= ticks and a nonnegative lag")
    target = [int(j == delay) for j in range(ticks)]
    return load(east, target, [0] * (ticks + lag))


def queue_block(program, n):
    """Count actual states and stroboscopic words at a common date."""
    if not 0 <= n <= 3:
        raise ValueError("use a small Queue word length (0..3)")
    panel = Board(0, header(program))
    rank = 3*n
    tick = panel.offsets(rank + 1)[rank] + 1
    samples = 1 << rank
    states, patterns = set(), set()
    for w in product("01", repeat=n):
        row = encode(program, "".join(w), "python")
        register = initial(program)
        for j, pair in enumerate(orbit(row, tick + 1)):
            if j == tick:
                break
            register = update(pair & 1, register)
        assert register == pair >> 1
        states.add(register)
        # Read ray one from the hidden right half at ticks t >= tick
        # with t a multiple of the panel period.
        word = 0
        for j in range((-tick) % panel.P + (samples - 1) * panel.P + 1):
            if (tick+j) % panel.P == 0:
                word = 2*word + (register & 1)
            register = flux(register)
        patterns.add(word)
    return tick, len(states), len(patterns)


def moving_pairs(width, length):
    """All free cells 1..width, with cell 0 low and width+1 high.

    The initial row before loading can have its rightmost high at site 1.
    At tick width that high reaches width+1 regardless of the western
    edits. The loader can fix all width+1 preceding cells independently.
    """
    if width < 0 or length < 0:
        raise ValueError("negative width or length")
    codes = set()
    for v in range(1 << width):
        x = (1 << (width+1)) | (v << 1)
        word = 0
        for _ in range(length):
            word = 4*word + (x & 3)
            x = flux(x)
        codes.add(word)
    return len(codes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=14)
    parser.add_argument("--length", type=int, default=128)
    args = parser.parse_args()
    if not 0 <= args.width <= 20 or args.length < 0:
        parser.error("use widths 0..20 and a nonnegative length")
    for n in range(3):
        t, states, samples = queue_block(Program(("0",)), n)
        print(f"Queue length {n} at tick {t}, {states} distinct registers, "
              f"{samples} distinct moving words")
    count = moving_pairs(args.width, args.length)
    print(f"{count} of {1 << args.width} profiles separated by "
          f"{args.length} adjacent moving pairs")


if __name__ == "__main__":
    main()
