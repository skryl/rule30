"""Literal generated CTS heads and single-site substitution on Turn packets."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_borrow.compass_bell_crest_borrow import compile_tape, epoch, route, seed, source, suffix
from research.hidden_tile.turn.hidden_tile_turn import MARKER, initial_site, install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def encode(w):
    program = compile_tape(w).translate(str.maketrans("KPG", "0I1"))
    r = install(program, 0)
    return Row(r.data+suffix(w, r.start+len(r.data)), r.start, r.left, "0")


def cells(h, m, n):
    size = 1+(epoch(h)-15)//18
    for j, _, _ in list(route(h, m, n))[:-1]:
        k = j//18+1
        yield j, 78*k, initial_site(size)-59*k
    yield epoch(h), 5519+5926*size, -1


@dataclass(frozen=True)
class Result:
    backend: str
    baseline: str
    altered: str
    contacts: tuple[tuple[int, int, int], ...]
    deadline: int
    report: int | None
    changed: int | None


def replay(h, m, n, *, swap=None, backend="auto"):
    """A swap supplies the pass number and both donor tallies."""
    bits = source(h, m, n)
    q = tuple(cells(h, m, n))
    deadline = q[-1][1]+1
    r = encode(seed(h, m, n))
    probes = [(t, x, 1) for _, t, x in q]+[(deadline, -194, 193)]

    def test(expected, flip):
        engine, hit = first(r, MARKER[:64], deadline, backend, site=-194, flip=flip)
        if hit is not None and hit < deadline:
            raise AssertionError(("ambiguous earlier prefix", hit))
        _, got = sample(r, probes, backend, flip=flip)
        match = got.pop() == MARKER
        if "".join(got) != expected or match != (expected[-1] == "1"):
            raise AssertionError((q, got, expected, match))
        return engine, deadline if match else None

    machine, report = test(bits, None)
    altered, changed = bits, report
    if swap is not None:
        i, a, b = swap
        if not 0 <= i < h or a >> i != m >> i or b >> i != n >> i:
            raise ValueError("expected a preterminal pass with equal remaining quotients")
        donor = source(h, a, b)
        # The orbit sampler records the replaced value just before the flip.
        flip = q[i][1:] if bits[i] != donor[i] else None
        _, changed = test(bits[:i+1]+donor[i+1:], flip)
        altered = bits[:i]+donor[i:]
    return Result(machine, bits, altered, q, deadline, report, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for arg in ("h", "m", "n"):
        parser.add_argument(arg, type=int)
    parser.add_argument("--swap", type=int, nargs=3, metavar=("PASS", "M", "N"))
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
