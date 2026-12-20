"""Find reset words with arbitrary unknown eastern pairs by a set search."""

from functools import cache
from itertools import product

# States are little-endian base-8 digits. Each digit is a nonempty
# subset of 00, 01, 1*. The drive from the west still uses all four bits.
KEYS = {
    "clear": "122002120", "first": "020202121", "middle": "122012121",
    "last": "122002121", "both": "020202020", "allThree": "012202021",
}
TARGET = {sum(1 << (int(t)+3*i) for i, t in enumerate(key)): name for name, key in KEYS.items()}
UNKNOWN = (1 << 27)-8
LOW = 0o111111111


def send(u, d):
    """One pair of physical Rule 30 updates, with e and f to the east."""
    a, b, e, f = u >> 1, u & 1, d >> 1, d & 1
    return 2*(a ^ (b | e))+(b ^ (e | f))


def mix(u, d):
    return sum(1 << i for i in {send(a, b) for a, b in product(range(4), repeat=2)
                                if u >> a & 1 and d >> b & 1})


MIX = tuple(tuple(mix(u, d) for d in range(16)) for u in range(16))


def table():
    """Packed transition table checked on all concrete inputs in Lean."""
    return sum(MIX[u][d] << (4*(u+16*d)) for u, d in product(range(16), repeat=2))


@cache
def _chunk(u, word):
    y = 0
    for i in (0, 3, 6):
        u = MIX[u][(word >> i) & 7]
        y |= ((u & 7) | ((u & 8) >> 1)) << i
    return y, u


def advance(s, d):
    a, u = _chunk(1 << d, s & 511)
    b, u = _chunk(u, (s >> 9) & 511)
    c, _ = _chunk(u, s >> 18)
    return a | (b << 9) | (c << 18)


def execute(c, digits):
    s = UNKNOWN | (1 << c)
    for d in digits:
        s = advance(s, int(d))
    return TARGET.get(s)


def discover():
    """Breadth-first search over both command values.

    Once all nine sets intersect, the two Cartesian products share a
    state. No common continuation can give two distinct fixed outputs
    in this abstraction. Constant settings use a separate search.
    """
    start = UNKNOWN | 1, UNKNOWN | 2
    queue, words = [start], {start: ""}
    found = {}
    for x, y in queue:
        w = words[x, y]
        if x in TARGET and y in TARGET:
            found.setdefault((TARGET[x], TARGET[y]), w)
        for d in range(4):
            a, b = advance(x, d), advance(y, d)
            common = a & b
            if ((common | common >> 1 | common >> 2) & LOW) == LOW:
                continue
            if (a, b) not in words:
                words[a, b] = w+str(d)
                queue.append((a, b))

    queue, words = [UNKNOWN | 3], {UNKNOWN | 3: ""}
    for x in queue:
        if x in TARGET:
            found.setdefault((TARGET[x], TARGET[x]), words[x])
        for d in range(4):
            a = advance(x, d)
            if a not in words:
                words[a] = words[x]+str(d)
                queue.append(a)
    return found


if __name__ == "__main__":
    print(hex(table()))
    for (a, b), w in sorted(discover().items()):
        print(a, b, w.zfill(20))
