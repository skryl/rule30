"""A recurring population count and carry with two causal tests.

The first input bit is carry, the remainder are independent operands.
The raw replay starts at the generated Weft precursor. The Duet outlet
is checked separately. Lean verifies the complete installed trajectory.
"""

from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.bobbin.trit.bobbin_trit import X, TABLE, accepted, advance, layer, other, raw, resume
from research.copper_guard.atlas.copper_guard_atlas import controller
from research.general.rule30.rule30 import binary


def labels(n):
    return tuple(k for k in range(1, n+1) for _ in range(k))


def span(n):
    return n*(n+1)//2+1


def program(bits):
    if not binary(bits):
        raise ValueError("expected a carry bit first")
    base = (int(bits[0]), *(2*int(b) for b in bits[1:]), *(1,)*span(len(bits)-1), 0, 0)
    return base+tuple(x for d in base for x in other(d))


def banks(n, r):
    if n < 0 or r < span(n):
        raise ValueError("need r at least n(n+1)/2 + 1")
    loc = lambda i, k: 5*((r+3)*i+r+k)+3
    p = tuple(loc(i+1, 0) for i in range(n))
    q = (loc(0, 0), *(loc(i+n+1, k) for i, k in enumerate(labels(n))))
    z = tuple(loc(n+1+span(n), span(n)+k) for k in range(r+1))
    return p, q, z


def patch(page, sites, bits):
    if bits is None:
        return page
    if len(binary(bits)) != len(sites) or len(set(sites)) != len(sites):
        raise ValueError("wrong number of distinct sites")
    v = list(page)
    for i, b in zip(sites, bits):
        v[i] = b
    return "".join(v)


def sweep(t, page, sites=()):
    """Consume the entire raw queue and check each indicated command."""
    if t % 5 != 4 or len(set(sites)) != len(sites):
        raise ValueError("expected phase four and distinct sites")
    seen, wanted = {}, set(sites)
    q = deque(page)
    for i in range(len(page)):
        b = q.popleft()
        word = TABLE[(t+i) % 5] if b == "1" else ""
        if i in wanted:
            if (t+i) % 5 != 2 or word != (X if b == "1" else ""):
                raise AssertionError("wrong append or skip")
            seen[i] = b
        q.extend(word)
    return t+len(page), "".join(q), "".join(seen[i] for i in sites)


class Count(NamedTuple):
    starts: tuple[int, int, int]
    inputs: str
    generated: str
    relay: str
    output: str
    index: int


def initial(bits, r):
    """Advance from the actual precursor, including every growth step."""
    n = len(bits)-1
    if r < span(n):
        raise ValueError("insufficient space around the target")
    spec = program(bits)
    t, page = resume(raw(spec))
    for s in range(3*r):
        if len(page) != 5*(s+9)*(n+3+span(n)):
            raise AssertionError("loss of alignment")
        page, t = advance(t, page, len(page)), t+len(page)
    if page != layer(spec, 3*r):
        raise AssertionError("wrong generated page")
    return t, page


def count(bits, r, origin, replace=None, relay=None):
    """Optional source edits act on one or both generated banks."""
    n = len(binary(bits))-1
    p, q, z = banks(n, r)
    j, page = origin
    if "".join(page[i] for i in p) != bits[1:]:
        raise AssertionError("wrong initial operands")
    k, next_page, operands = sweep(j, patch(page, p, replace), p)
    m = operands.count("1")
    expected = bits[0]+"".join("1" if i == m else "0" for i in labels(n))
    generated = "".join(next_page[i] for i in q)
    if generated != expected or generated.count("1") != m+int(bits[0]):
        raise AssertionError("wrong generated signals")
    t, final_page, actual = sweep(k, patch(next_page, q, relay), q)
    _, _, output = sweep(t, final_page, z)
    number = actual.count("1")
    if output != "0"*number+"1"+"0"*(r-number):
        raise AssertionError("wrong population count")
    return Count((j, k, t), operands, generated, actual, output, number)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101")
    parser.add_argument("--table", default="0110")
    parser.add_argument("--control", default="00")
    parser.add_argument("--round", type=int)
    parser.add_argument("--replace")
    parser.add_argument("--relay")
    args = parser.parse_args()
    mode, flag, out = controller(args.table, args.control)
    print("Controller", mode, "decision", flag, "outlet", out)
    if flag:
        print("First empty from precursor", accepted(raw(program(args.bits))))
    else:
        r = span(len(args.bits)-1) if args.round is None else args.round
        print(count(args.bits, r, initial(args.bits, r), args.replace, args.relay))
