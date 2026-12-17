"""Reproduce the small masks and sharp pair witness in the Diagonal proofs."""
from functools import lru_cache

from research.watch_head_canal.lane.watch_head_canal_lane import hop
from research.watch_head_canal.rigidity.watch_head_canal_rigidity import B, possible

N = len(B)
FULL = (1 << N)-1


def spin(m, d):
    """At bit i return m's bit at (i+d) mod 533."""
    return ((m | (m << N)) >> (d % N)) & FULL


@lru_cache(None)
def masks(width):
    """All possible starting phases for a known prefix over width updates."""
    if not 1 <= width <= 7:
        raise ValueError("expected 1 to 7 updates")
    if width == 1:
        return tuple(sum(1 << i for i in range(N) if possible(i, z)) for z in range(4))
    base, prev = masks(1), masks(width-1)
    return tuple(base[z % 4] & spin(prev[hop(z) % len(prev)], -40)
                 for z in range(4**width))


def jointly(d, width):
    """A common high prefix with a single rightmost difference."""
    row = masks(width)
    result = 0
    for z, m in enumerate(row):
        result |= m & spin(row[z ^ 1], d)
    return result


def survivors(length, width=2):
    """Each width-update subinterval must have a suitable local prefix."""
    if width > length:
        raise ValueError("window too short")
    for d in range(N):
        m = active = jointly(d, width)
        for _ in range(length-width):
            active = m & spin(active, -40)
        while active:
            i = (active & -active).bit_length()-1
            yield i, (i+d) % N
            active &= active-1


def witness(i, j, steps):
    """Extend the shared high word two bits at a time on the initial row."""
    def search(z, t):
        if t == steps:
            return z
        for k in range(4):
            y = initial = z+(k << (2*t))
            for _ in range(t):
                y = hop(y)
            if (possible((i-40*t) % N, y)
                    and possible((j-40*t) % N, y ^ 1)):
                answer = search(initial, t+1)
                if answer is not None:
                    return answer
        return None

    z = search(0, 0)
    if z is None:
        return None
    return tuple((v << 2) | (B[p-1] << 1) | B[p-2] for p, v in ((i, z), (j, z ^ 1)))


def main():
    print("Wall", hex(sum(x << i for i, x in enumerate(B))))
    for z, m in enumerate(masks(1)):
        print("Mask", z, hex(m))
    for i, j in survivors(22):
        if (j-i) % N > N//2:
            continue
        stop = next((w, k) for w in range(3, 6)
                    for m in [jointly(j-i, w)] for k in range(23-w)
                    if not m >> ((i-40*k) % N) & 1)
        print("Pair", i, j, "excluded by width", stop[0], "at tick", stop[1])
    for i, j in survivors(21):
        if (j-i) % N <= N//2 and all(jointly(j-i, 5) >> ((i-40*k) % N) & 1
                                        for k in range(17)):
            seeds = witness(i, j, 21)
            if seeds:
                print("21 updates", i, j, *map(hex, seeds))


if __name__ == "__main__":
    main()
