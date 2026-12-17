"""Regeneration of a Fibonacci controller on a literal binary Bobbin run."""
from argparse import ArgumentParser

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load, scan, send

CORE = tuple(map(int, "33413413402424013"))
SHORT = ("", "2233111334001103",
         "22331002202211003311020110144000313431001331031123311033103")


def card(r):
    k = (r+3) % 5
    return "0"*k+"1"+"0"*(5-k)


def stock(n, short):
    if n < 0 or (short and n > 2):
        raise ValueError("the short examples cover zero to two rounds")
    if short:
        return tuple(map(int, SHORT[n]))
    return CORE*(5**(4*n)-1)


def encode(w):
    return load("".join(map(card, w))+"000")


def step(t, w):
    return t+len(w), "".join(TABLE[(t+i) % 5] for i, r in enumerate(w) if r == "1")


def run(n, left="", right="", *, short=True, erase=None):
    if set(left)-set("0124") or set(right)-set("014"):
        raise ValueError("use 0124 on the left and 014 on the right")
    if erase is not None and not 0 <= erase < n:
        raise ValueError("erase must select a round starting from zero")
    u, v, r = tuple(map(int, left)), tuple(map(int, right)), stock(n, short)
    t, w = 0, encode(u+CORE+v+r)
    for _ in range(2):
        t, w = step(t, w)
    rows = []
    for k in range(n+1):
        if State(4, u+CORE+v+r) != scan(t, w):
            raise AssertionError("return")
        rows.append((t, len(u), len(v), "".join(map(str, v[:32]))))
        if k == n:
            break
        c = CORE
        for j, q in enumerate((4, 3, 4, 3)):
            if scan(t, w) != State(4, u+c+v+r):
                raise AssertionError("binary state")
            if j == 3:
                if c[-1] != 1:
                    raise AssertionError("parent")
                pos = sum(len(TABLE[i]) for i in u+c[:-1])
            a, d, b, s = send(4, u), send(4, c), send(q, v), send(q, r)
            if (a.write, d.write, b.write, s.write) != (4, q, q, 4):
                raise AssertionError("phase")
            u, c, v, r = a.ones, d.ones, b.ones, s.ones
            t, w = step(t, w)
        if c != (4, 2)+CORE+(0,) or w[pos:pos+5] != "00100":
            raise AssertionError("regeneration")
        u += (4, 2)
        if k == erase:
            w = w[:pos+2]+"0"+w[pos+3:]
        else:
            v = (0,)+v
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(0, 1, 2))
    parser.add_argument("--left", default="")
    parser.add_argument("--right", default="")
    parser.add_argument("--erase", type=int)
    parser.add_argument("--uniform", action="store_true")
    args = parser.parse_args()
    if args.uniform and args.n > 1:
        parser.error("use the short stock for two rounds")
    for row in run(args.n, args.left, args.right, short=not args.uniform, erase=args.erase):
        print(*row)
