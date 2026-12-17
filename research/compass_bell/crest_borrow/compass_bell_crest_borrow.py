"""Replay the generated heads, fixed detector, and a separate single-cell edit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_grid_pace.compass_bell_crest_grid_pace import (
    C, D, G, MARK, N, P, U, V, W, counts, epoch, heads,
)
from research.hidden_tile.buffer.hidden_tile_buffer import MARKER, install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def seed(h, m, n):
    if h < 0 or not 0 <= m < 2**h or not 0 <= n <= 2**h:
        raise ValueError("invalid clock or operands")
    return C*3**h+U*m+D*n+N*(2**h-n)+V*n+N*(2**h-m)+W*m+G*3**h+P


def span(h, i):
    return 2*(3**(h-i)+2*2**h+2**i)


def compile_tape(w):
    h, m, n = counts(w)

    def digit(i):
        return ("P", "G", "K", "P")[2*(m >> i & 1)+(n >> i & 1)]

    return "".join("P"*(span(h, i)-1)+digit(i) for i in range(h))+digit(h)


def suffix(w, cap):
    """Ordinary Rule 30, indexing back from the moving eastern edge."""
    binary(w)
    size = 2*len(w)+2
    tip = max(0, cap)+size-1
    mask = (1 << (tip+1-cap))-1
    z = int((("1"*(len(w)+1))+"0"+w)[::-1], 2)
    for _ in range(tip):
        z = (z ^ ((z << 1) | (z << 2))) & mask
    return f"{z:0{tip+1-cap}b}"


def encode(w):
    r = install(compile_tape(w))
    return Row(r.data+suffix(w, r.start+len(r.data)), r.start, r.left, "0")


def route(h, m, n):
    length = 1+(epoch(h)-15)//18
    j = 0
    for i in range(h):
        slot = j+2*3**(h-i-1)+(m >> i)+(n >> i)
        site = 10*(913*length+5)-9+141*(length-slot)-119
        yield (18*slot+3, 830*slot+782, site)
        j += span(h, i)
    yield epoch(h), 350+62914*length, -1


@dataclass(frozen=True)
class Result:
    backend: str
    heads: str
    cells: tuple[tuple[int, int], ...]
    deadline: int
    first: int | None
    checked: int
    edited: int | None


def source(h, m, n):
    w = seed(h, m, n)
    selected = {j for j, _, _ in route(h, m, n)}
    out = []
    for j, (bit, _) in enumerate(heads(w, epoch(h)+1)):
        if j in selected:
            out.append(bit)
        if j % 36 == MARK and bit == "1" and j < epoch(h):
            raise AssertionError(("early source mark", j))
    return "".join(out)


def replay(h, m, n, *, edit=None, backend="auto"):
    if edit is not None and not 0 <= edit < h:
        raise ValueError("expected the index of a preterminal generated head")
    bits = source(h, m, n)
    w = seed(h, m, n)
    q = list(route(h, m, n))
    deadline = q[-1][1]+1
    r = encode(w)
    probes = [(t, i, 1) for _, t, i in q]
    if edit is not None and bits[edit] != "1":
        raise ValueError("the chosen head must be high for a nontrivial clear")
    flip = None if edit is None else probes[edit][:2]
    if edit is not None:
        probes = probes[:edit+1]+probes[-1:]
    # A missing 64-bit prefix excludes the full mark at all earlier ticks.
    engine, hit = first(r, MARKER[:64], deadline, backend, site=-194, flip=flip)
    if hit is not None and hit < deadline:
        raise AssertionError(("ambiguous earlier prefix", hit))
    probes.append((deadline, -194, 193))
    _, got = sample(r, probes, backend, flip=flip)
    match = got.pop() == MARKER
    if edit is None:
        expected = bits
    else:
        expected = bits[:edit+1]+str(int((m >> edit) < (n >> edit)))
    if "".join(got) != expected or match != (expected[-1] == "1"):
        raise AssertionError((q, got, expected, match))
    return Result(engine, "".join(got), tuple(p[:2] for p in probes[:-1]),
                  deadline, deadline if match else None, deadline, edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for arg in ("h", "m", "n"):
        parser.add_argument(arg, type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
