"""Half adders on a Rule 30 tape with independent, returning records."""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WIDTH = 300
BASE = 0x9e6dabc053cdb5780a79babc04f375791ee01a5b94ff8e886c93cdb57809e6dabc94f875e02
LEFT = 0xe7d66e760b4098b275bef3ff0210d1d17e3c6ece98e40000000000000000000000000000000
RIGHT = 3 << 214
MARKER = "1111101001100011"
PAIRS = tuple(product((0, 1), repeat=2))


def record(a, b):
    if (a, b) not in PAIRS:
        raise ValueError("expected two bits")
    return BASE ^ (LEFT*a) ^ (RIGHT*b)


def text(x, width=WIDTH):
    return f"{x:0{width}b}"[::-1]


def encode(words, blank, width):
    """Record 0 is rightmost, the next record starts at -width."""
    data = "".join(text(word, width) for word in reversed(words))
    tail = text(blank, width)
    return Row(data, width-len(data), tail[::-1], tail)


def inputs(a, b):
    if len(binary(a)) != len(binary(b)):
        raise ValueError("input lengths must agree")
    return list(zip(map(int, a), map(int, b)))


def seed(a, b):
    return encode([record(*p) for p in inputs(a, b)], BASE, WIDTH)


def cycle(word, neighbor, width):
    """All phases on fixed rays. The two-neighbor test uses the next record."""
    z = word | (neighbor << width)
    current = []
    for _ in range(15):
        current.append(z)
        z ^= (z >> 1) | (z >> 2)
    assert z % (1 << width) == word
    return current


def validate():
    """Check all 16 seams and all 300 stationary phases on each seam."""
    assert not LEFT & RIGHT
    for (a, b), right in product(PAIRS, repeat=2):
        z = record(a, b)
        assert ((z >> 212) & 1, (z >> 214) & 1) == (a, b)
        phases = cycle(z, record(*right), WIDTH)
        other = cycle(record(a, 1-b), record(*right), WIDTH)
        assert phases[1] ^ other[1] == (1 << 215) | (1 << (212 if a else 214))
        for t in range(WIDTH):
            start = (215-t) % WIDTH
            view = phases[t % 15] >> start & 65535
            assert (text(view, 16) == MARKER) == (t == 7 and a == b == 1)


def verify(values, a, b):
    """The arguments are nine sampled windows along the same moving rays."""
    words = [int(x[::-1], 2) for x in values]
    assert words[-1] == words[0] == record(a, b)
    branch = 212 if a else 214
    other = 214 if a else 212
    assert (words[1] >> branch) & 1 == 1-b
    assert (words[1] >> other) & 1 == 1
    assert (words[1] >> 215) & 1 == a ^ b
    assert (words[2] >> 212) & 1 == (words[2] >> 215) & 1 == b
    assert (words[3] >> 211) & 1 == a & b
    assert (words[3] >> 215) & 1 == 1-(a ^ b)
    assert (words[4] >> 208) & 1 == (words[6] >> 204) & 1 == a & b
    assert (words[4] >> 215) & 1 == (words[5] >> 208) & 1 == a ^ b
    assert (words[7] >> 215) & 1 == b


def replay(a, b, *, extra=30, backend="auto"):
    """One ordinary orbit, including every detector tick in the sampled interval."""
    items = inputs(a, b)
    if extra < 0:
        raise ValueError("expected nonnegative additional ticks")
    end = WIDTH*len(items)+extra
    requests = [(t, 215, 16) for t in range(end+1)]
    for i in range(len(items)):
        for k in {0, 20*i, 20*len(items)}:
            requests.extend((15*k+t, -WIDTH*i+15*k+t, WIDTH)
                            for t in (0, 1, 2, 3, 7, 9, 11, 14, 15))
    requests = sorted(set(requests))
    name, words = sample(seed(a, b), requests, backend)
    obs = dict(zip(requests, words))
    hits = [j for j in range(end+1) if obs[j, 215, 16] == MARKER]
    assert hits == [WIDTH*i+7 for i, p in enumerate(items) if p == (1, 1)]
    outputs = []
    for i, (x, y) in enumerate(items):
        for k in {0, 20*i, 20*len(items)}:
            verify([obs[15*k+t, -WIDTH*i+15*k+t, WIDTH]
                    for t in (0, 1, 2, 3, 7, 9, 11, 14, 15)], x, y)
        v = obs[WIDTH*i+7, 215, 16]
        outputs.append((WIDTH*i+7, int(v[0]), int(v[7])))
        assert outputs[-1][1:] == (x & y, x ^ y)
    return name, outputs, hits


def compare(a, b, i, k=0, *, backend="auto"):
    """Replace only the selected cell and check the short local dependency."""
    x, y = inputs(a, b)[i]
    if k < 0 or i < 0:
        raise ValueError("expected nonnegative time and index")
    start = -WIDTH*i+15*k
    cell = start+(213 if x else 215)
    requests = [(15*k+1, cell, 1), (15*k+2, start+214, 1), (15*k+3, start+214, 1)]
    _, out = sample(seed(a, b), requests, backend, flip=(15*k+1, cell))
    assert list(map(int, out)) == [1-y, 1-y, x & (1-y)]
    return cell, out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", nargs="?", default="101100")
    parser.add_argument("right", nargs="?", default="110110")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    validate()
    name, output, hits = replay(args.left, args.right, backend=args.backend)
    print("tick  carry  sum")
    for j, c, s in output:
        print(f"{j:4}  {c:5}  {s:3}")
    print(f"All records restored on {name}. Detector ticks {hits}.")


if __name__ == "__main__":
    main()
