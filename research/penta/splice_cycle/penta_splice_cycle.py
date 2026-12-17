"""Build the needed part of an infinite western control a column at a time."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits, KEY, PACKET, west, windows
from research.general.rule30.rule30 import Row


def columns(cycle, length, backend="auto"):
    """Return the last 'length' bits of the periodic program's western tape.

    Columns move east one cell per tick. The bit at time zero of each
    new column follows from its final bit and its two eastern neighbors.
    One cycle and the fixed phase-three packet suffice to start. This
    routine never sees the initial accumulator.
    """
    if not cycle or length < 0:
        raise ValueError("need a nonempty cycle and a nonnegative length")
    period = 65*len(cycle)
    stride = 92*len(cycle)
    stock = west(cycle, backend)+bits(PACKET[0], 8)
    if length <= stride:
        return stock[stride-length:stride]
    out = bytearray()
    mask = (1 << period)-1
    a = b = 0
    for i in range(length+8):
        f = a | b
        if i < len(stock):
            low = int(stock[-1-i])
        else:
            low = out[i-stride] ^ (f.bit_count() & 1)
        out.append(low)
        y = f << 1
        # Parallel prefix XOR fills ticks 1 through period-1.
        k = 1
        while k < period:
            y ^= y << k
            k *= 2
        a, b = (y ^ -low) & mask, a
    return "".join(map(str, out[:7:-1]))


def replay(cycle, d, count, backend="auto", *, edit=None):
    if count < 0 or (edit is not None and not 0 <= edit < count):
        raise ValueError("invalid count or edit")
    n = 92*count
    deck = columns(cycle, n, backend)
    row = Row(deck+bits(PACKET[d], 8), -n)
    flip = None if edit is None else (65*edit+13, -27*edit-4)
    points = list(windows(count))
    size = len(cycle)
    if size < count:
        points.insert(2*size, (65*size, -n+65*size, n-92*size))
    engine, words = sample(row, points, backend, flip=flip)
    if size < count:
        # The entire visible western field has returned after one cycle.
        assert words.pop(2*size) == deck[92*size:]
    states = [d]
    for i in range(count):
        p, b = cycle[i % size]
        register, opcode = words[2*i:2*i+2]
        assert register == str(b)+bits(PACKET[d], 8)
        c = d | b
        assert opcode == bits(KEY[p]+131072+262144*c, 19)
        d = c ^ (i == edit) ^ (p == 0)
        states.append(d)
    assert words[-1] == bits(PACKET[d], 8)
    return engine, states


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cycle", nargs="+", choices=["00", "01", "10", "11"])
    parser.add_argument("--count", type=int, default=100)
    parser.add_argument("--data", type=int, choices=(0, 1), default=0)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    cycle = [tuple(map(int, pb)) for pb in args.cycle]
    backend, states = replay(cycle, args.data, args.count, args.backend, edit=args.edit)
    print(f"{backend}, {args.count} generated wires in {65*args.count} ticks")
    print("".join(map(str, states)))


if __name__ == "__main__":
    main()
