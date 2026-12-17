"""Rebuild the exact nine-cell ancestry test for a delayed contact."""
from functools import cache

from research.canal.ancestry.canal_ancestry import origins, parents
from research.canal.ancestry_eight.canal_ancestry_chart import incoming, packed

WORDS = (0x1e, 0x3e, 0x5e, 0x7a, 0x9e, 0xb6, 0xfe, 0x11e,
         0x13e, 0x15e, 0x1b6, 0x1be, 0x1de, 0x1f6)


def chart():
    items = []

    @cache
    def live(p, n, v, k):
        return not k or any(live((p-1) % 13, n, z % (1 << n), k-1)
                            for z in parents(p, n, v))

    @cache
    def reject(p, n, v, k):
        """Shorten the strip whenever no possible past reaches it."""
        assert k
        for i in range(1, n+1):
            r = v % (1 << i)
            if not live(p, i, r, k):
                j = next(s for s in range(1, k+1) if not live(p, i, r, s))
                if n != i or j != k:
                    return reject(p, i, r, j)
                break
        assert n <= 12
        row = n | p << 4 | k << 8 | v << 12
        for y in parents(p, n, v):
            j = reject((p-1) % 13, n+1, y, k-1)
            assert j < 128
            row |= j << (24 + 7*(y >> (n-1)))
        items.append(row)
        return len(items)-1

    roots = [reject(3, 9, v, 8) if not v & 1 and incoming(v) and v not in WORDS else 0
             for v in range(512)]
    return items, roots


def table():
    items, roots = chart()
    assert len(items) == 105
    return ("private def page : Nat → Nat\n"
            + "\n".join(packed(items, 35, 52))
            + "\n\nprivate def rootPage : Nat → Nat\n"
            + "\n".join(packed(roots, 64, 7)) + "\n")


def witnesses():
    return [min(origins(3, 9, z, 8)) for z in WORDS]


if __name__ == "__main__":
    print(table())
    print(*map(hex, witnesses()))
