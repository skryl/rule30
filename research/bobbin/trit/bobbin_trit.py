"""Growing trits, an enabled NOR gate and its causal tests.

Advance the raw original-five trajectory from Weft's generated
precursor. The first digit is the first operand. The optional
physical controller replay checks the same independent guard as
bobbin_weft.py. Lean proves the combined installed trajectory.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.weft.bobbin_weft import accepted, advance, resume
from research.copper_guard.atlas.copper_guard_atlas import controller
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, P, W, X, Y, Z
from research.general.rule30.rule30 import binary

BLOCKS = X, P, Z, Y
PRINT = Y, P, W, X
SPOT = 1, 0, 3


def validated(v, alphabet=4):
    v = tuple(v)
    if not v or any(d not in range(alphabet) for d in v):
        raise ValueError("expected a nonempty sequence of valid digits")
    return v


def raw(v):
    return "".join(PRINT[d]+X+X for d in validated(v))+"0000"


def image(v, n):
    """Normal form of any unguarded X, P, Z, Y word after n sweeps."""
    if n < 0:
        raise ValueError("negative sweep")
    return "".join(Y if d == 3 else Y*((n+d)//3)+BLOCKS[(n+d) % 3] for d in validated(v))


def layer(v, n):
    return "".join(image((d,), n)+Y+Y for d in validated(v))


def other(d):
    return (d+1) % 3, (d+2) % 3


def pack(v):
    return tuple(j for d in validated(v, 3) for j in (d, *other(d)))


def probe(n, k):
    return 5*(n//3+int(k < n % 3))+SPOT[k]


def write(t, page, offset):
    """Replay through a head, one additional command, and its actual append."""
    tape = advance(t, page, offset)
    bit = int(tape[0])
    body = tape[1:]+(TABLE[(t+offset) % 5] if bit else "")
    if advance(t+offset, tape, 1) != body:
        raise AssertionError("wrong append")
    return bit, tape[1:], body


def rotate(v, sweeps):
    v = validated(v, 3)
    if sweeps < 0:
        raise ValueError("negative sweep count")
    w = pack(v)
    t, page = resume(raw(w))
    for n in range(sweeps):
        if t % 5 != 4 or page != layer(w, n) or len(page) != 5*(n+9)*len(v):
            raise AssertionError("incorrect trit sweep")
        states = []
        for i, d in enumerate(v):
            reads = []
            for k in range(3):
                pos = 5*(n+9)*i+probe(n, k)
                bit, _, _ = write(t, page, pos)
                if TABLE[(t+pos) % 5] != BLOCKS[(k+1) % 3]:
                    raise AssertionError("wrong active rule")
                reads.append(bit)
            if sum(reads) != 1 or reads.index(1) != (d+n) % 3:
                raise AssertionError("incorrect one-hot control")
            states.append(reads.index(1))
        yield tuple(states)
        page, t = advance(t, page, len(page)), t+len(page)


def gate(a, b, live):
    if a not in (0, 1) or b not in (0, 1) or live not in (0, 1):
        raise ValueError("expected three Boolean inputs")
    return 2*a, 2*b, (1 if live else 3), *other(2*a), *other(2*b), *other(1)


def positions(r):
    return 5*r+3, 5*(2*r+3)+3, 5*(3*r+6)+3


class Result(NamedTuple):
    sweep: int
    width: int
    inputs: tuple[int, int]
    output_time: int
    result: int


def run_gate(a, b, live, rounds, suppress=None):
    """Optionally clear one generated high result, at the indicated round."""
    if rounds < 0:
        raise ValueError("negative round count")
    if suppress is not None and (not 0 <= suppress < rounds or (a, b, live) != (0, 0, 1)):
        raise ValueError("can only suppress a high result within the replay")
    v = gate(a, b, live)
    t, page = resume(raw(v))
    for r in range(rounds):
        j, size = t, len(page)
        n = 3*r
        if suppress is None or r <= suppress:
            if t % 5 != 4 or size != 15*(n+9)-5*((n+1)//3)*(1-live) or page != layer(v, n):
                raise AssertionError("incorrect nominal gate page")
        elif size != 15*(n+9)-5*(r-suppress):
            raise AssertionError("incorrect growth deficit")
        p, q, out = positions(r)
        inputs = tuple(write(t, page, i)[0] for i in (p, q))
        if inputs != (a, b):
            raise AssertionError("operands changed")
        page, t = advance(t, page, len(page)), t+len(page)
        if r == suppress:
            if page[out] != "1":
                raise AssertionError("expected a high")
            page = page[:out]+"0"+page[out+1:]
        flag, _, _ = write(t, page, out)
        if flag != int(live and not (a or b) and (suppress is None or r < suppress)):
            raise AssertionError("wrong enabled NOR")
        if any(jj % 5 != 2 for jj in (j+p, j+q, t+out)):
            raise AssertionError("incorrect probe phase")
        yield Result(j, size, inputs, t+out, flag)
        for _ in range(2):
            page, t = advance(t, page, len(page)), t+len(page)


def intervene(a, b, r, z, t):
    """Independent source edits at the two generated operand sites."""
    if min(r, z, t) < 0 or max(z, t) > 1:
        raise ValueError("invalid round or replacement")
    j, page = resume(raw(gate(a, b, 1)))
    for _ in range(3*r):
        page, j = advance(j, page, len(page)), j+len(page)
    p, q, out = positions(r)
    edited = list(page)
    edited[p], edited[q] = str(z), str(t)
    future = advance(j, "".join(edited), len(page))
    return write(j+len(page), future, out)[0]


def alternative(live):
    """A matched command with opposite head and exactly equal queue tails."""
    t, page = resume(raw(gate(0, 0, live)))
    future = advance(t, page, len(page))
    k = positions(0)[2]
    return t+len(page)+k, write(t+len(page), future, k)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="001", help="two operands, then enable")
    parser.add_argument("--table", default="0110")
    parser.add_argument("--control", default="00")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--suppress", type=int)
    args = parser.parse_args()
    a, b, live = map(int, binary(args.bits))
    mode, flag, out = controller(args.table, args.control)
    print("Controller", mode, "decision", flag, "outlet", out)
    if flag:
        print("First empty from precursor", accepted(raw(gate(a, b, live))))
    else:
        for reading in run_gate(a, b, live, args.rounds, args.suppress):
            print(reading)
