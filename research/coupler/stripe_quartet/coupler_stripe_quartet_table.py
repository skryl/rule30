"""Finite certificates for five-cell continuations of opposite source bits."""

from argparse import ArgumentParser


def step(s, q):
    """Ordinary five-site update preceded by one and the complement of q."""
    x = [1, 1-q]+[(s >> i) & 1 for i in range(5)]
    return sum((a ^ (b | c)) << i
               for i, (a, b, c) in enumerate(zip(x, x[1:], x[2:])))


def table(p):
    def missing(v):
        return v >> 8 != p and (v >> 3) & 3 != p
    nodes = {v for v in range(1024) if missing(v)}
    forward = {v: {32*step(v//32, q)+step(v % 32, 1-q) for q in range(2)} & nodes
               for v in nodes}
    reverse = {v: set() for v in nodes}
    for v in nodes:
        for u in forward[v]:
            reverse[u].add(v)

    def reach(graph):
        d = dict.fromkeys(nodes, 0)
        for _ in range(9):
            d = {v: 1+max((d[u] for u in graph[v]), default=0) for v in nodes}
        return d

    left, right = reach(reverse), reach(forward)
    score = sum((left[v]+16*right[v]) << (8*v) for v in nodes)
    core = {v for v in nodes if left[v] == right[v] == 9}
    possible = {v: 1 << (v//32) for v in core}
    changed = True
    while changed:
        changed = False
        for v in core:
            for u in forward[v] & core:
                old = possible[v]
                w = possible[u]
                possible[v] |= ((w << 32) | (w >> 160)) & ((1 << 192)-1)
                changed |= old != possible[v]
    for v, w in possible.items():
        for d in (2, 4):
            if (w >> (32*d+v % 32)) & 1:
                raise AssertionError((v, d))
    return score, possible


def lean(p):
    score, possible = table(p)
    print("import Rule30.CouplerStripeQuartetPair")
    print()
    print(f"/-! Finite path certificate for command {p}. -/")
    print("namespace Rule30.WriteChain.Quartet")
    print("set_option Elab.async false")
    print("set_option maxRecDepth 8192")
    print("set_option maxHeartbeats 4500000")
    print()
    print(f"def cert{p} : Table where")
    print(f"  bound := {score:#x}")
    print("  ends")
    for v in sorted(possible):
        print(f"    | {v} => {possible[v]:#x}")
    print("    | _ => 0")
    print()
    print(f"theorem valid{p} : cert{p}.Valid {p} := by")
    print("  unfold Table.Valid")
    print("  decide +kernel")
    print()
    print("end Rule30.WriteChain.Quartet")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("command", type=int, choices=range(4))
    lean(parser.parse_args().command)
