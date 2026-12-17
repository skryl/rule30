"""A universal obstruction to repeating the Triplet length flag.

Represent an arbitrary eastern half-line by just its first 19 bits.
At every tick *both* outside bits are permitted, independently. Reachable
prefixes form a superset of genuine rows. The compressed certificate is
checked all over again on unrestricted rows in QuickStopTripletLimit.
"""
from argparse import ArgumentParser

from research.quick_stop.overview.quick_stop import pack, tick
from research.quick_stop.free.quick_stop_free import HITS

WIDTH = 19
BEATS = 6
CLOCK = 0x7C3
WITNESS = 0x3FE44974E
FLAGS = (12, 14)


def reason(bits, width, t):
    """Minimum visible width certifying a hit or a raised flag, else 0."""
    if t % 11:
        return 0
    if bits >> 6 & 31 in HITS:
        return 11
    return next((i for i in FLAGS if i <= width and bits >> (i-1) & 1), 0)


def layers():
    """Overapproximate the rows that can still satisfy every check."""
    steps = [{bits for bits in range(14, 1 << WIDTH, 64)
              if not reason(bits, WIDTH, 0)}]
    for t in range(11*BEATS):
        c = CLOCK >> (t % 11) & 1
        targets = {tick(z + (u << WIDTH), c) % (1 << WIDTH)
                   for z in steps[-1] for u in range(2)}
        steps.append({z for z in targets if not reason(z, WIDTH, t+1)})
    return steps


def match(layer, bits, width):
    """Return the first prefix in a cover, including its length."""
    for n in range(11, width+1):
        key = n, bits % (1 << n)
        if key in layer:
            return key
    return None


def cover(steps):
    """Trim redundant high bits, walking backwards from the contradiction."""
    assert not steps[-1]
    table = [{} for _ in steps]
    for t in reversed(range(len(steps)-1)):
        c = CLOCK >> (t % 11) & 1

        def need(bits, n):
            return reason(bits, n, t+1) or match(table[t+1], bits, n)[0]

        state = set()
        for bits in steps[t]:
            n = max(need(tick(bits + (u << WIDTH), c), WIDTH) for u in range(2))
            # One extra bit may distinguish transitions to different prefixes.
            if n < WIDTH:
                for u in range(2):
                    image = tick(bits % (1 << n) + (u << n), c)
                    if not reason(image, n, t+1) and not match(table[t+1], image, n):
                        n += 1
                        break
            state.add((n, bits % (1 << n)))
        for n, z in sorted(state):
            if not match(table[t], z, n):
                table[t][n, z] = len(table[t])
    return table


def prove(table):
    """Check a compressed cover without using the source sets."""
    assert len(table) == 11*BEATS+1 and not table[-1]
    for bits in range(14, 1 << WIDTH, 64):
        assert reason(bits, WIDTH, 0) or match(table[0], bits, WIDTH)
    for t, layer in enumerate(table[:-1]):
        c = CLOCK >> (t % 11) & 1
        for n, z in layer:
            assert 11 <= n <= WIDTH and 0 <= z < 1 << n
            for u in range(2):
                image = tick(z + (u << n), c)
                assert reason(image, n, t+1) or match(table[t+1], image, n)


def witness():
    """Six checks are possible at ticks 0 through 55 on a single row."""
    z = WITNESS
    for t in range(11*BEATS+1):
        if t % 11 == 0:
            yield z & ((1 << WIDTH)-1)
        z = tick(z, CLOCK >> (t % 11) & 1)


def lean(table):
    """Print the packed data in QuickStopTripletLimitTable.lean."""
    print("def layer : Nat → Cover")
    for t, layer in enumerate(table[:-1]):
        c = CLOCK >> (t % 11) & 1
        labels, routes = [], []
        assert len(layer) <= 512
        for n, z in layer:
            labels.append(z | n << 39)
            for u in range(2):
                image = tick(z + (u << n), c)
                key = match(table[t+1], image, n)
                routes.append(0 if reason(image, n, t+1) else table[t+1][key])
        print(f"  | {t} => ⟨{len(layer)},0x{pack(45,labels):x},0x{pack(9,routes):x}⟩")
    print("  | _ => ⟨0,0,0⟩")
    assert len(table[0]) <= 256
    print()
    print("def starts : Nat → Nat")
    for q in range(64):
        slots = []
        for k in range(32):
            z = 14 + (q % 32)*64 + (q // 32)*4096 + k*16384
            key = match(table[0], z, WIDTH)
            slots.append(0 if reason(z, WIDTH, 0) else table[0][key])
        print(f"  | {q} => 0x{pack(8,slots):x}")
    print("  | _ => 0")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="print the packed cover")
    args = parser.parse_args()
    steps = layers()
    cert = cover(steps)
    prove(cert)
    if args.lean:
        lean(cert)
    else:
        print("Possible prefixes at each check", *(len(s) for s in steps[::11]))
        print("Compressed states", sum(map(len, cert)))
        print("Six-check example", *(hex(z) for z in witness()))


if __name__ == "__main__":
    main()
