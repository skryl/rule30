"""A repeating Rule 30 half-adder and its stationary first report."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.penta_toll_swift.bell.penta_toll_swift_bell import advance, channels, read


class Sample(NamedTuple):
    marker: str
    left: int
    sum_bit: int
    carry: int


class Trial(NamedTuple):
    first: int
    mark: int
    pair: tuple
    markers: tuple
    gates: tuple
    changes: tuple


def origin(n):
    if n < 0:
        raise ValueError("the delay parameter must be nonnegative")
    return 648+40*n


def seed(b, c, d):
    if b not in (0, 1) or c not in (0, 1) or d % 8:
        raise ValueError("supply two literal bits and a multiple of eight")
    # Starting at D, the three fixed changes are +3 high, +17 low, +19 high.
    return Row(f"11110{b}001110{c}00010110000", d, "00000111", "11100000")


def packed(b, c, d, through, flips=(), last_ray=119):
    """Evolve every tick, retaining the exact west-moving prefix."""
    if through < 0 or last_ray < 23:
        raise ValueError("invalid cone")
    x = seed(b, c, d)
    mask = (1 << (last_ray+1))-1
    state = int.from_bytes(bytes([7])*(last_ray//8+1), "little")
    state = ((state & ~((1 << 24)-1)) | int(x.data[::-1], 2)) & mask
    edits = {}
    for tick, site in flips:
        j = site+tick-d
        if not 0 <= j <= last_ray or not 0 <= tick <= through:
            raise ValueError("diagnostic outside the retained cone")
        edits[tick] = edits.get(tick, 0) ^ (1 << j)
    rows = []
    for t in range(through+1):
        state ^= edits.get(t, 0)
        rows.append(state)
        state = advance(state, t, mask)
    return rows


def sample(rows, d, t):
    def cell(i):
        return read(rows[t], t, i+t-d)
    marker = ''.join(str(cell(i)) for i in range(-35, -28))
    return Sample(marker, cell(-2), cell(1), cell(2))


def signal(y):
    """The complete detector. No input, date, prior state or counter."""
    return ((y.marker == "1101110" and not y.sum_bit and not y.carry) or
            (y.marker == "1001001" and not y.left) or y.marker == "1111111")


def replay(n, b, c, *, stored=None, reverse_sum=False):
    d = origin(n)
    mark = d+115
    flips = []
    if stored is not None:
        if not 611 <= stored <= mark-4:
            raise ValueError("the changed stored bit must be between 611 and T−4")
        flips.append((stored, mark-1-stored))
    if reverse_sum:
        flips.append((mark-2, 1))
    rows = packed(b, c, d, mark+2, flips)
    first = next(t for t in range(mark+3) if signal(sample(rows, d, t)))
    marks = tuple(sample(rows, d, t) for t in range(mark, mark+3))
    pair = (marks[0].sum_bit, marks[0].carry)
    gates = []
    for t, i in ((mark-3, 0), (mark-2, 1), (mark-1, 1)):
        triple = tuple(read(rows[t], t, i+t-d+k) for k in range(3))
        output = read(rows[t+1], t+1, i+1+t+1-d)
        gates.append((t, i, triple, output))
    # The final triple here has its center at site 2 and emits the carry.
    u = c ^ int(stored is not None)
    v = b ^ int(reverse_sum)
    if first != mark+u+v or pair != (u ^ v, u & v):
        raise RuntimeError("the observed report or answer was incorrect")
    if tuple(y.marker for y in marks) != ("1101110", "1001001", "1111111"):
        raise RuntimeError("the physical marker changed")
    if gates[-1][2] != (1, u ^ v, 1-u) or gates[-1][3] != (u & v):
        raise RuntimeError("the carry did not use the generated sum")
    return Trial(first, mark, pair, marks, tuple(gates), tuple(flips))


def echo(b, c, sum_flip=False, carry_flip=False):
    """A separate placement with a later four-site measurement."""
    changes = []
    if sum_flip:
        changes.append((643, -359))
    if carry_flip:
        changes.append((643, -358))
    rows = packed(b, c, 168, 993, changes, last_ray=825)
    sent = tuple(read(rows[643], 643, j) for j in (117, 116))
    received = channels(rows[993], 993, 168)
    if sent != received or sent != ((b & c) ^ int(carry_flip), (b ^ c) ^ int(sum_flip)):
        raise RuntimeError("the answer did not reach the receiver")
    return received


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--stored", type=int, help="reverse the stored upper digit at this tick")
    parser.add_argument("--reverse-sum", action="store_true", help="reverse only the complemented sum at T−2")
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--echo", action="store_true", help="also check the separate placement D = 168")
    args = parser.parse_args()
    try:
        print("BC    Marker    Sum    Carry    First report")
        for b, c in product(range(2), repeat=2):
            r = replay(args.delay, b, c, stored=args.stored, reverse_sum=args.reverse_sum)
            print(f"{b}{c}    {r.mark:6}    {r.pair[0]:3}    {r.pair[1]:5}    {r.first:12}")
            if args.details:
                if r.changes:
                    print("  Separate changes at (tick, site)", r.changes)
                for t, i, triple, value in r.gates:
                    print("  Tick", t, "sites", i, "through", i+2, triple, "next center", value)
                print("  Spatial markers", *(m.marker for m in r.markers))
        if args.echo:
            print("BC    Carry and sum received at tick 993 without earlier diagnostics")
            for b, c in product(range(2), repeat=2):
                print(f"{b}{c}   ", echo(b, c))
                for s, k in product(range(2), repeat=2):
                    echo(b, c, s, k)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
