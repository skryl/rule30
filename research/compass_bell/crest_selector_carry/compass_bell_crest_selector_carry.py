"""Carry a launch difference to every sufficiently late power-of-two test."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_selector_cascade.compass_bell_crest_selector_cascade import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def rays(row, limit):
    """Two time traces, each packed with tick zero at bit zero."""
    x = int("".join(str(row[i]) for i in range(-19, 2*limit+5))[::-1], 2)
    a = b = 0
    for n in range(limit+1):
        a |= (x & 1) << n
        b |= ((x >> 1) & 1) << n
        x ^= (x >> 1) | (x >> 2)
    return a, b


def accumulate(x, cap):
    """Parity of all earlier bits on each tick."""
    x = (x << 1) & cap
    k = 1
    while k < cap.bit_length():
        x ^= (x << k) & cap
        k *= 2
    return x


def route(t, fields, on, off):
    """Diagnostic installer. It uses both upper traces."""
    cap = (1 << (t+len(fields)+1))-1
    mask = 1 << t
    program = []
    for i, field in enumerate(binary(fields)):
        # Row i+1 of Pascal's triangle mod two, shifted by t.
        mask ^= mask << 1
        b = cap if field == "0" else 0

        def extend(pair, first):
            x, y = pair
            high = accumulate(x | y, cap) ^ b ^ (cap if first else 0)
            low = accumulate(x | high, cap) ^ b
            return low, high

        left, right = extend(on, 0), extend(off, 0)
        first = 1-(((left[0] ^ right[0]) & mask).bit_count() % 2)
        if first:
            left, right = extend(on, 1), extend(off, 1)
        if ((left[0] ^ right[0]) & mask).bit_count() % 2 != 1:
            raise AssertionError(("lost difference", i))
        on, off = left, right
        program.append(str(first)+field)
    return "".join(program)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    tick: int
    launch_site: int
    indices: tuple[int, ...]
    launched: str
    idle: str


def build(w, a, fields):
    if a == binary(w).count("1") % 2:
        raise ValueError("use a different from the parity of w to separate the starting bits")
    t = 112+435*len(w)+17*w.count("1")

    def board(program, launch):
        return encode(w, a, 1-a, 0, 1, program, launch)

    v = [rays(board("", on), t+len(fields)) for on in (True, False)]
    program = route(t, fields, *v)
    return t, program, board(program, True), board(program, False)


def replay(w, a, fields, backend="auto"):
    t, program, x, y = build(w, a, fields)
    site = 119+510*len(w)
    if [i+x.start for i, (p, q) in enumerate(zip(x.data, y.data)) if p != q] != [site]:
        raise AssertionError("wrong launch cell")
    if program[1::2] != fields:
        raise AssertionError("changed a supplied field")
    indices = (0,)+tuple(1 << k for k in range(len(fields).bit_length()) if t < (1 << k))
    probes = [(t+i, t-19-i, 1) for i in indices]
    machine, first = sample(x, probes, backend)
    _, second = sample(y, probes, backend)
    if any(a == b for a, b in zip(first, second)):
        raise AssertionError(("lost physical difference", first, second))
    return Result(machine, len(x.data), t, site, indices, "".join(first), "".join(second))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("pattern")
    parser.add_argument("repeat", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.w, args.a, args.pattern*args.repeat, args.backend))
