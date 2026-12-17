"""Build a finite check for changing only the fifth warning cell."""
from functools import cache

from research.canal.ancestry.canal_ancestry import parents
from research.canal.ancestry_eight.canal_ancestry_chart import packed
from research.queue_veto.gate.queue_veto_gate import WORDS


def chart():
    items = []

    @cache
    def live(p, n, z, k):
        return not k or any(live((p-1) % 13, n, y % (1 << n), k-1)
                            for y in parents(p, n, z))

    @cache
    def reject(p, n, v, k):
        assert k
        for i in range(1, n+1):
            r = v % (1 << i)
            if not live(p, i, r, k):
                j = next(s for s in range(1, k+1) if not live(p, i, r, s))
                if n != i or j != k:
                    return reject(p, i, r, j)
                break
        assert n <= 16
        row = n | p << 5 | k << 9 | v << 14
        for y in parents(p, n, v):
            j = reject((p-1) % 13, n+1, y, k-1)
            assert j < 256
            row |= j << (30 + 8*(y >> (n-1)))
        items.append(row)
        return len(items)-1

    single = {}
    for v in WORDS:
        if v != 0x1f6:
            single[v] = reject(3, 9, v ^ 16, 6)

    roots = []
    for z in range(0x1f6, 1 << 14, 512):
        if not live(3, 14, z ^ 16, 3):
            roots.append(reject(3, 14, z ^ 16, 3))
        else:
            roots.append(reject(3, 14, z, 19))
    return items, single, roots


def table():
    items, single, roots = chart()
    assert len(items) == 116
    return ("private def page : Nat → Nat\n"
            + "\n".join(packed(items, 48, 62))
            + "\n\nprivate def source : Nat → Nat\n"
            + "\n".join(f"  | {v:#x} => {j}" for v, j in single.items())
            + "\n  | _ => 0\n\nprivate def last : Nat := "
            + hex(sum(j << (8*i) for i, j in enumerate(roots)))+"\n")


if __name__ == "__main__":
    print(table())
