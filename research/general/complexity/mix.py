"""Fixed parity masks for ordinary directed reachability. See MIX.md."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.general.complexity import matrix, merge, parity


def shape(n):
    if n < 1:
        raise ValueError("expected at least one vertex")
    d = (n-1).bit_length()
    return d, d+1


def ticks(n, tests=None):
    """Exact tick with one pass over the given number of lane tests."""
    d, b = shape(n)
    if tests is None:
        tests = (n*n+1)*b
    return 5208 + (67800*(6*n*b)**d+15588)*tests


def bit(g, n, x, y):
    return g >> (n*x+y) & 1


def path(n, x, z, graph):
    """One shortest path, with pauses at z. Used only during synthesis and checks."""
    d, _ = shape(n)
    seen, todo = {x}, deque([(x,)])
    while todo:
        w = todo.popleft()
        if w[-1] == z:
            return w + (z,)*((1 << d)+1-len(w))
        for y in range(n):
            if bit(graph, n, w[-1], y) and y not in seen:
                todo.append(w+(y,))
                seen.add(y)
    return None


def half(vectors):
    """Choose a parity mask that hits at least half of the nonzero vectors."""
    by_low = {}
    for v in vectors:
        if not v:
            raise ValueError("zero vector in protected set")
        by_low.setdefault(v & -v, []).append(v)
    mask = 0
    for low in sorted(by_low, reverse=True):
        group = by_low[low]
        hits = sum((v & mask).bit_count() & 1 for v in group)
        if 2*hits < len(group):
            mask |= low
    return mask


def masks(vectors, b):
    for _ in range(b):
        m = half(vectors)
        yield m
        vectors = [v for v in vectors if (v & m).bit_count() % 2 == 0]


def incoming(n, b, graph, vertex):
    return sum(((1 << b)-1) << (b*i) for i in range(n)
               if i == vertex or bit(graph, n, i, vertex))


def layer(n, b, graph, state, bank):
    result = 0
    for j in range(n):
        v = state & incoming(n, b, graph, j)
        for r, m in enumerate(bank):
            result |= (((v & m).bit_count() & 1) << (j*b+r))
    return result


def trial(n, x, paths):
    """Choose one shared mask bank per layer. Keep only still-protected paths."""
    d, b = shape(n)
    live = dict.fromkeys(paths, 1 << (b*x))
    layers = []
    for t in range(1 << d):
        vectors = [s & incoming(n, b, g, paths[g][t+1]) for g, s in live.items()]
        bank = tuple(masks(vectors, b))
        layers.append(bank)
        keep = {}
        for g, state in live.items():
            v = layer(n, b, g, state, bank)
            if v >> (b*paths[g][t+1]) & ((1 << b)-1):
                keep[g] = v
        if (len(live)-len(keep))*(1 << b) > len(live):
            raise AssertionError("per-layer bound violated")
        live = keep
    if 2*len(live) < len(paths):
        raise AssertionError("trial lost more than half of the paths")
    return tuple(layers), live


@dataclass(frozen=True)
class Layout:
    n: int
    x: int
    z: int
    trials: tuple

    def lanes(self, g):
        """Evaluate just the small matrices. No permutations or CA evolution."""
        _, b = shape(self.n)
        for scheme in self.trials:
            state = 1 << (b*self.x)
            for bank in scheme:
                state = layer(self.n, b, g, state, bank)
            yield (state >> (b*self.z)) & ((1 << b)-1)

    def fields(self):
        """Emit constant or single-copy fields. No graph values enter this method."""
        d, b = shape(self.n)
        width = b*self.n
        for scheme in self.trials:
            for lane in range(b):
                for j in range(parity.size(width, d)-1):
                    pin = matrix.command(width, d, b*self.x, b*self.z+lane, j,
                                         parity.CODES, mode=13)
                    if isinstance(pin, int):
                        yield 0, str(pin)
                        continue
                    t, i, k = pin
                    u = i//b
                    v, r = divmod(k, b)
                    if not (scheme[t][r] >> i & 1):
                        yield 0, "0"
                    elif u == v:
                        yield 0, "1"
                    else:
                        yield 2+self.n*u+v, "X"
                yield 0, "L"
                yield 1, "LL"
        yield 1, "L"

    def values(self, g):
        return [0, 1, *(g >> i & 1 for i in range(self.n**2))]

    @property
    def time(self):
        return ticks(self.n, len(self.trials)*shape(self.n)[1])


def compile_layout(n, x, z):
    """Exhaustive offline construction, intended for small n."""
    shape(n)
    if not 0 <= x < n or not 0 <= z < n:
        raise ValueError("invalid endpoint")
    # Self-loops are already forced, so one representative per class suffices.
    slots = [1 << (n*i+j) for i in range(n) for j in range(n) if i != j]
    todo = {}
    for k in range(1 << len(slots)):
        g = sum(p for i, p in enumerate(slots) if (k >> i) & 1)
        w = path(n, x, z, g)
        if w is not None:
            todo[g] = w
    out = []
    while todo:
        scheme, hit = trial(n, x, todo)
        out.append(scheme)
        for g in hit:
            del todo[g]
    if len(out) > n*n+1:
        raise AssertionError("too many trials")
    return Layout(n, x, z, tuple(out))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, default=3, choices=range(1, 5))
    parser.add_argument("--replay", action="store_true", help="run the two-vertex demo")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--cost", type=int, help="only compute the bound for N vertices")
    args = parser.parse_args()
    if args.cost is not None:
        print(args.cost, "vertices,", ticks(args.cost), "ticks at full trial count")
        return
    n = 2 if args.replay else args.vertices
    board = compile_layout(n, 0, n-1)
    print(n, "vertices,", len(board.trials), "trials,", board.time, "ticks")
    for g in range(1 << (n*n)):
        if any(board.lanes(g)) != (path(n, 0, n-1, g) is not None):
            raise AssertionError("incorrect reachability")
    print("checked", 1 << (n*n), "graphs on one mask family", flush=True)
    if args.replay:
        program = list(board.fields())
        for g in (1, 2):
            engine, t, site, _, result = merge.replay(program, board.values(g), args.backend)
            print(engine, "edge", (0, g-1), "tick", t, "site", site, "raw", result, flush=True)
            if (t, result) != (board.time, g-1):
                raise AssertionError("unexpected cell")


if __name__ == "__main__":
    main()
