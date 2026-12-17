"""Regenerate HiddenTileDrumCover.lean on stdout using only the Python standard library.

The Lean kernel checks the resulting numbers independently. Bit 0 means
the westernmost cell of a raw word. Positive search uses XOR against
the field, so the first nonzero discrepancy can be found by counting
trailing zeroes. During proof extraction all words are raw again.
"""
from functools import cache

PHASES = (7185, 1594, 2891, 2425, 3855, 401, 4859)


@cache
def cold(p, j, w):
    a = PHASES[p % 7]
    return ((a | (a << 13)) >> ((j + 3 + p // 7) % 13)) % (1 << w)


def positive(K):
    """Close terminal states by local forward steps, extension and binary splitting."""
    A = {(0, 1, 1): 0, (87, 1, 1): 0, (63, 6 ^ cold(63, 0, 5), 5): 0}
    for k in range(1, K + 1):
        edges = []
        for p in range(91):
            for z in range(1, 1 << k, 2):
                target = slide(p, k, xdiff(p, k, z))
                if not target:
                    continue
                _, q, h, y = target
                edges.append(((p, z, k), (q, xdiff(q, h, y), h)))
        while True:
            size = len(A)
            for u, v in edges:
                if u in A:
                    continue
                p, z, h = u
                short = (p, z % (1 << (k - 1)), k - 1)
                if short in A:
                    A[u] = A[short]
                elif v in A:
                    A[u] = A[v] + 1
            for h in range(k - 1, 0, -1):
                for p in range(91):
                    for z in range(1, 1 << h, 2):
                        if (p, z, h) in A:
                            continue
                        left = p, z, h + 1
                        right = p, z + (1 << h), h + 1
                        if left in A and right in A:
                            A[p, z, h] = max(A[left], A[right])
            if len(A) == size:
                break
    return A


def xdiff(p, n, x):
    return x ^ cold(p, 0, n)

def act(A, p, n, z):
    for k in range(1, n + 1):
        v = (p, xdiff(p, k, z % (1 << k)), k)
        if v in A:
            return k
    return 0

def slide(p, n, z):
    v = z << 2 | cold(p, -2, 2)
    y = (v ^ (v >> 1 | v >> 2)) % (1 << n)
    q = (p - 6) % 91
    delta = y ^ cold(q, 0, n)
    if not delta:
        return None
    m = (delta & -delta).bit_length() - 1
    return (m, (q + 7 * m) % 91, n - m, y >> m)

def successors(p, n, z):
    return (z << 1 | cold(p, -1, 1)) ^ (z | z >> 1)

def prior(p, n, z):
    q = (p - 1) % 91
    for hi in range(4):
        y = hi << n - 1
        for k in range(n - 1, 0, -1):
            y |= (z >> k & 1 ^ int((y >> k) % 4 != 0)) << k - 1
        if y & 1 != cold(q, 0, 1) and cold(q, -1, 1) == 0:
            continue
        if successors(q, n, y) % (1 << n) == z:
            yield (hi, y)

def possible(K, D):
    """Collect every reachable short prefix, allowing either eastern bit at each tick."""
    H = 1 << K - 1
    M = 2 * H - 1
    out = []
    F = [set(range(M + 1))] * 91
    for d in range(D + 1):
        def prefixes(X):
            keys = [X]
            for k in reversed(range(K)):
                keys.append({i % (1 << k) for i in keys[-1]})
            return keys[::-1]

        if d == 0:
            out.append([prefixes(F[0])] * 91)
        else:
            out.append([prefixes(X) for X in F])
        G = [set() for _ in F]
        for t, X in enumerate(F):
            c = cold(t, -1, 1)
            e = cold(t, 0, 1)
            S = G[(t + 1) % 91]
            for i in X:
                if not c and i & 1 != e:
                    continue
                z = ((i << 1 | c) ^ (i | i >> 1)) & M
                S.add(z)
                if i < H:
                    S.add(z ^ H)
        F = G
    return out

def synth(K, D):
    """Retain just the nodes needed for all first exposed discrepancies."""
    A = positive(K)
    F = possible(K, D)
    out = []

    def add(p, n, z, g, d, name, *args):
        out.append((p, n, z, g, d, name, *args))
        return len(out) - 1

    def split(p, n, z, L, R):
        a, b = (out[L], out[R])
        return add(p, n, z, max(a[3], b[3]), max(a[4], b[4]), 'split', L, R)

    @cache
    def pos(p, n, z):
        if p in (0, 87) and z & 1:
            return add(p, n, z, 0, 0, 'end')
        if p == 63 and n >= 5 and (z % 32 == 6):
            return add(p, n, z, 0, 0, 'end')
        cost = A[p, xdiff(p, n, z), n]
        s = slide(p, n, z)
        if s:
            m, q, h, y = s
            for k in range(1, h + 1):
                u = y % (1 << k)
                if A.get((q, xdiff(q, k, u), k), 10000) < cost:
                    child = pos(q, k, u)
                    return add(p, n, z, max(0, out[child][3] + 1 - m), 0, 'step', m, child)
        return split(p, n, z, pos(p, n + 1, z), pos(p, n + 1, z + (1 << n)))

    @cache
    def local(p, n, z, d):
        Z = []
        for hi, y in prior(p, n, z):
            q = (p - 1) % 91
            k = min(K, n + 1)
            w = y % (1 << k)
            assert w not in F[d - 1][q][k], (p, n, z, d, q, k, w)
            Z.append((hi, y, avoid(q, k, w, d - 1)))
        return add(p, n, z, 0, 1 + max([out[t][4] for h, y, t in Z] + [0]), 'back', *Z)

    def avoid(p, n, z, d):
        for k in range(1, n + 1):
            for l in range(1, d + 1):
                if z % (1 << k) not in F[l][p][k]:
                    return local(p, k, z % (1 << k), l)
        assert False

    def solve(p, n, z):
        k = act(A, p, n, z)
        if k:
            return pos(p, k, z % (1 << k))
        if z not in F[D][p][n]:
            return avoid(p, n, z, D)
        assert n < K, (p, n, z)
        return split(p, n, z, solve(p, n + 1, z), solve(p, n + 1, z + (1 << n)))
    R = {p: solve(p, 1, 1 - cold(p, 0, 1)) for p in range(91) if not cold(p, -1, 1)}
    return (out, R)

def pack(row, D):
    """Recompute guard and latency bounds in postorder, and pack the 96-bit node."""
    p, w, z, g, d, name, *args = row
    mode = ['end', 'split', 'step', 'back'].index(name)
    m = 0
    refs = [0] * 4
    if mode == 1:
        refs[0], refs[1] = args
    if mode == 2:
        m, refs[0] = args
    if mode == 3:
        for i, y, j in args:
            refs[i] = j
    if mode == 0:
        g = 0
        lo = hi = {0: 90, 87: 94, 63: 98}[p]
    elif mode == 1:
        h1, l1, r1 = D[refs[0]]
        h2, l2, r2 = D[refs[1]]
        g = max(h1, h2)
        lo = min(l1, l2)
        hi = max(r1, r2)
    elif mode == 2:
        gh, lh, rh = D[refs[0]]
        g = max(1, gh + 1 - m)
        lo = lh + 7 * m - 6
        hi = rh + 7 * m - 6
    else:
        g = 0
        lo = 127
        hi = 0
    assert lo >= 0 and hi < 128
    D.append((g, lo, hi))
    fields = p + (w << 7) + (g << 11) + (d << 16) + (z << 20)
    command = (mode << 32) + (m << 34)
    children = sum(j << (40 + 10 * i) for i, j in enumerate(refs))
    return fields + command + children + (lo << 80) + (hi << 87)

def code(W, R):
    D = []
    table = sum((pack(row, D) << 96 * k for k, row in enumerate(W)))
    links = sum((j << 10 * p for p, j in R.items()))
    return f'''import Rule30.HiddenTileDrumCheck

/-! Complete absorption of the first exposed difference with
nine prior ticks of stationary protection. -/
namespace Rule30.HiddenTile.Drum.Absorb

def table : Nat := {table:#x}
def links : Nat := {links:#x}

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 5000 in
theorem certificate : verified table {len(W)}=true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem phases : roots table links {len(W)} := by
  unfold roots
  decide +kernel

theorem absorbs {{p : Nat}} (u : p<91) (l : field p (-1)=false) :
    Good p 1 16 9 (!field p 0).toNat 6 112 :=
  completeness certificate phases u l

end Rule30.HiddenTile.Drum.Absorb
'''


if __name__ == "__main__":
    print(code(*synth(12, 9)), end="")
