"""Check each adjacent write on a short-period instance of the growth theorem.

The seed has two ones, at 0 and 1. Ray 3 complements every tick.
This example exercises the general argument at period 1, not the
addresses of the much slower, four-input switch.
"""

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


RANKS = (3, 8, 29, 400, 87867)


def traces(ranks, start, backend):
    count = 1 << len(ranks)
    windows = [(start+t, -start-t, ranks[-1]+1) for t in range(3*count)]
    return sample(Row("11"), windows, backend)


def compare(rows, ranks, start, i):
    """Use the companion with the same old receiver and opposite sender."""
    a, b = ranks[i], ranks[i+1]
    length = 1 << i
    partners = []
    for k in (1, 3):
        t = start+k*length
        x, y = rows[start], rows[t]
        if x[:a] != y[:a] or x[a] == y[a]:
            raise AssertionError(("sender", start, a, k))
        if x[b] == y[b]:
            partners.append((k, t))
    if len(partners) != 1:
        raise AssertionError(("partner", start, a, partners))
    k, other = partners[0]
    if rows[start+length][b] == rows[other+length][b]:
        raise AssertionError(("output", start, b))
    u = next(t for t in range(length) if rows[start+t+1][b] != rows[other+t+1][b])
    x, y = rows[start+u], rows[other+u]
    if x[b] != y[b] or x[b-1] != "0" or y[b-1] != "0" or x[b-2] == y[b-2]:
        raise AssertionError(("raw write", start, b, u))
    for z in (start+u, other+u):
        if int(rows[z+1][b]) != int(rows[z][b-2]) ^ int(rows[z][b]):
            raise AssertionError(("local rule", z, b))
    return k, u, int(x[b]), int(rows[start+u+1][b])


def replay(ranks=RANKS, start=200000, backend="auto"):
    """Check a full sweep and a consecutive chain from every launch in it."""
    name, rows = traces(ranks, start, backend)
    count = 1 << len(ranks)
    words = set()
    result = []
    for launch in range(count):
        word = tuple(int(rows[launch][j]) for j in ranks)
        words.add(word)
        for i, j in enumerate(ranks):
            other = launch+(1 << i)
            if rows[launch][:j] != rows[other][:j] or rows[launch][j] == rows[other][j]:
                raise AssertionError(("rank", i, j, launch))
        t = launch
        chain = []
        for i in range(len(ranks)-1):
            chain.append(compare(rows, ranks, t, i))
            t += 1 << i
        result.append(tuple(chain))
    if len(words) != count:
        raise AssertionError(("incomplete sweep", len(words), count))
    return name, result


if __name__ == "__main__":
    engine, paths = replay()
    print(engine, len(paths), "consecutive chains", sum(map(len, paths)), "links")
    for n, row in enumerate(paths[0]):
        print("rays", RANKS[n:n+2], "companion, delay, old, new", row)
