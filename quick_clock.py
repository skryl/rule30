"""Replay every tick of the eight-tick Rule 30 controller."""

import argparse


BASE = (193347, 17193643, 77265391, 27123683, 9517739, 445739, 1793067, 1129131,
        1105891, 1957859, 9494499, 771855, 76046307, 18546343, 944143, 1539)


def initial_clock(j):
    """Site -j, for j >= 0."""
    if j < 8:
        return (1, 0, 1, 0, 1, 0, 1, 1)[j]
    return int((j-8) % 7 != 1)


def successor(x):
    for d in range(8):
        x = (2*x + int(d < 7)) ^ (x | (x >> 1))
    return x


def run(x, rounds):
    """Physical Rule 30 in a cone and an independent right-word update."""
    origin = 8*rounds + 3
    row = (x << (origin+1)) | sum(initial_clock(j) << (origin-j)
                                  for j in range(origin+1))
    hits, sums, words = [], [], []
    for n in range(rounds):
        assert row >> (origin+1) == x
        words.append(x)
        q, a, r, s = (x >> i & 1 for i in (0, 2, 3, 4))
        assert x & 7 in (0, 3, 7)
        u = int(not a and not r and s)
        expected = (q, 1-q, q, (1-q) & r, q & (1-(a & (r | s))),
                    (1-q) & r, q & (a ^ (r | s)), 0)
        for d in range(8):
            t = 8*n+d
            assert (row >> origin) & 1 == int(d < 7)
            assert (row >> (origin+1)) & 1 == expected[d]
            alarm = (row >> origin) & 7 == 0
            total = (row >> (origin-1)) & 7 == 7
            assert alarm == bool(d == 7 and q and u)
            assert total == bool(d == 6 and expected[6])
            if alarm:
                hits.append(t)
            if total:
                sums.append(t)
            row ^= (row >> 1) | (row >> 2)
            origin -= 1
        x = successor(x)
        assert x & 1 == 1-(q & u)
    assert row >> (origin+1) == x
    words.append(x)
    return words, hits, sums


def chain(a, b, c, suffix, rounds):
    x = 132619 | (a << 4) | (b << 11) | ((1-c) << 16) | (suffix << 20)
    words, hits, sums = run(x, rounds)
    first = 1-(a & b)
    assert words[3] & 31 == (first*3 | (c << 4))
    assert words[4] & 3 == 3*(1-(first & c))
    assert [t for t in hits if t < 32] == ([23] if not first else [31] if c else [])
    return words, hits, sums


def gate(g, a, b, c, suffix, rounds):
    x = BASE[g] | (a << 21) | (b << 22) | (c << 4) | (suffix << 69)
    words, hits, sums = run(x, rounds)
    first = g >> (a+2*b) & 1
    assert words[8] & 3 == first*3
    assert int(words[8] & 28 == 16) == c
    assert words[9] & 3 == 3*(1-(first & c))
    assert (63 in hits) == (not first)
    assert (71 in hits) == bool(first and c)
    return words, hits, sums


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--chain", nargs=3, type=int, metavar=("A", "B", "C"))
    group.add_argument("--gate", nargs=4, type=int, metavar=("G", "A", "B", "C"))
    group.add_argument("--word", type=lambda s: int(s, 0))
    group.add_argument("--check", action="store_true")
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--rounds", type=int, default=20)
    args = parser.parse_args()
    if args.rounds < 9 or args.suffix < 0:
        parser.error("use at least nine rounds and a nonnegative suffix")
    if args.check:
        for i in range(8):
            abc = (i & 1, (i >> 1) & 1, i >> 2)
            chain(*abc, args.suffix, args.rounds)
            for g in range(16):
                gate(g, *abc, args.suffix, args.rounds)
        print("Checked all eight short chains and all 128 gate settings.")
        return
    if args.word is not None:
        if args.word < 0 or (args.word & 7) not in (0, 3, 7):
            parser.error("the word must be nonnegative and 0, 3 or 7 modulo 8")
        words, hits, sums = run(args.word, args.rounds)
    else:
        abc = args.gate[1:] if args.gate else (args.chain or [1, 0, 1])
        if any(v not in (0, 1) for v in abc):
            parser.error("use bits for A, B and C")
        if args.gate:
            if not 0 <= args.gate[0] < 16:
                parser.error("G must be between 0 and 15")
            words, hits, sums = gate(*args.gate, args.suffix, args.rounds)
        else:
            words, hits, sums = chain(*abc, args.suffix, args.rounds)
    print("Initial word", hex(words[0]))
    print("Low bytes", " ".join(f"{x & 255:02x}" for x in words))
    print("Register", "".join(str(x & 1) for x in words))
    print("Alarms", hits)
    print("Sums", sums)


if __name__ == "__main__":
    main()
