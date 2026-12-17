"""Two-sweep Fibonacci growth and the finite self-copy obstruction in Bobbin."""
from argparse import ArgumentParser
from itertools import product

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, generations, load, send, steer


def apply(p, w):
    a = send(p[0], w)
    b = send(p[1], a.ones)
    return (a.write, b.write), b.ones


def alphabet(p):
    return {(4, 3): {0, 1, 4}, (3, 4): {1, 2, 4}}[p]


def check():
    """Generate the finite leads independently of the Lean list."""
    points = tuple(product(range(5), repeat=2))
    todo = set()
    centers = 0
    for target in ((4, 3), (3, 4)):
        allowed = alphabet(target)
        for p, r in product(points, range(5)):
            q, y = apply(p, (r,))
            if q == target and r in allowed:
                if p != target or set(y)-allowed:
                    raise AssertionError("inverse alphabet")
            for j, v in enumerate(y):
                if r != v:
                    continue
                centers += 1
                if p == target and set(y[:j]) <= allowed:
                    continue
                if q == target:
                    raise AssertionError("forbidden arrival")
                todo.add((q, y[j+1:]))
    archive = set()
    while todo:
        p, w = todo.pop()
        if not w or (p, w) in archive:
            continue
        if p in ((4, 3), (3, 4)) and set(w) <= alphabet(p):
            continue
        archive.add((p, w))
        q, y = apply(p, w[:1])
        if q in ((4, 3), (3, 4)):
            raise AssertionError("arrival from a forced lead")
        todo.add((q, w[1:]+y))
    return centers, sorted(archive)


def image(w):
    return tuple(i for r in w for i in ((0, 1), (0,))[r])


def example(data, twice=True):
    """Use a literal binary tape to grow an independent binary-residue word."""
    if set(data)-set("01"):
        raise ValueError("enter a binary word")
    w = tuple(map(int, data))
    prefix = (0, 0, 0, 0, 3)+((1, 1, 1, 1, 2) if twice else ())
    n = 4 if twice else 2
    raw = load(steer(3, prefix+w))
    result = list(generations(raw, 2+n))
    if result[2][-1] != State(3, prefix+w):
        raise AssertionError("installation")
    if twice and result[4][-1] != State(3, prefix[:5]+image(w)):
        raise AssertionError("first pass")
    if result[-1][-1] != State(3, image(image(w)) if twice else image(w)):
        raise AssertionError("last pass")
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="01")
    parser.add_argument("--single", action="store_true")
    args = parser.parse_args()
    try:
        centers, leads = check()
        print("tested centers", centers, "finite leads", len(leads))
        for k, (t, _, state) in enumerate(example(args.data, not args.single)):
            print(k, t, state.write, "".join(map(str, state.ones)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
