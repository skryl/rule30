"""An active growing prefix absorbs transport with bounded command times."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_borrow.compass_bell_crest_borrow import seed as core_seed, span as core_span, suffix
from research.compass_bell.crest_grid_pace.compass_bell_crest_grid_pace import MARK, P, counts, heads
from research.hidden_tile.buffer.hidden_tile_buffer import DRIVE, MARKER, _inverse, _stripe
from research.hidden_tile.turn.hidden_tile_turn import WORDS, _under, packet
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def seed(h, m, n):
    return P*(2**h)+core_seed(h, m, n)


def span(h, i):
    return core_span(h, i)+2*(2**(h+i))


def total(h):
    return sum(span(h, i) for i in range(h))


def epoch(h):
    return 18*total(h)+36*4**h+15


def tick(h, j):
    s = total(h)
    if j > 18*s:
        return 78*s+21+1020*(j-18*s-1)
    if j == 0:
        return 0
    k, r = divmod(j, 18)
    return 78*k+((18, 21, 50)[r] if r < 3 else 75+r)


def space(h):
    return 540*4**h+208


def program(w):
    h, m, n = counts(w)

    def digit(i):
        return "I10I"[2*(m >> i & 1)+(n >> i & 1)]

    return "".join("I"*(span(h, i)-1)+digit(i) for i in range(h))+digit(h)


def encode(w):
    h = counts(w)[0]
    radius = space(h)
    gates = program(w)
    target = _stripe(-198, -194)+MARKER[:-1]
    tape = _inverse(target, 1, "00")+"001"
    cold = (WORDS[0]*(3*radius+1))[-(78*radius+1):]
    terminal = _inverse(tape, 68*radius+10, DRIVE)+cold
    data = _under(terminal, 69)+packet("I")
    for command in reversed(gates):
        data = _under(data, 78)+packet(command)
    z = 10*radius+59*(len(gates)+1)
    out = Row(data+"0"+suffix(w, z+1), z-len(data), "01", "0")
    if len(out.data) != 282*radius+371*len(gates)+580+2*len(w):
        raise AssertionError("incorrect finite patch size")
    return out


def cells(h, m, n):
    z = 10*space(h)+59*(total(h)+2)
    s = 0
    for i in range(h):
        slot = s+2*2**(h+i)+2*3**(h-i-1)+(m >> i)+(n >> i)
        j = 18*slot+3
        yield j, tick(h, j), z-59*(slot+1)
        s += span(h, i)
    yield epoch(h), tick(h, epoch(h)), -1


def source(h, m, n):
    w = seed(h, m, n)
    watch = {j for j, _, _ in cells(h, m, n)}
    out = []
    for j, (bit, _) in enumerate(heads(w, epoch(h)+1)):
        if j in watch:
            out.append(bit)
        if j % 36 == MARK and bit == "1" and j < epoch(h):
            raise AssertionError(("early source mark", j))
    return "".join(out)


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
