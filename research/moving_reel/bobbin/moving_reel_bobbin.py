"""A split-input stationary alarm for Bobbin's four/five depth family."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit, encode, start, upper
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags, tree
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def right(n):
    if n < 0:
        raise ValueError("negative depth")
    digits = "33333"
    for _ in range(n):
        digits = digits.replace("3", "333033")
    return digits


def source(i, j):
    return load(tags(("" if i is None else tree(i)) + right(j)) + "0000")


def companion(j):
    """Use the same periodic phase below 0 without a western discrepancy."""
    k = start(0)
    return Row("".join(str(bit(12+x)) for x in range(k, 0)) + upper(j), k, LEFT)


def status(i, j):
    """Check ordinary Bobbin sweeps up to first blank or a survival certificate."""
    rows = []
    for t, u, s in literal(source(i, j), (j if i is None else i)+4):
        rows.append((t, s))
        if not u:
            return rows, t
        if s.write == 4 and s.ones and 3 not in s.ones:
            return rows, None
    raise AssertionError("no terminal certificate")


def decode(word, lo):
    """The first two deviations from the periodic wall around site zero."""
    def edge(direction):
        for r in range(0, len(word)):
            site = direction * r
            if not lo <= site < lo + len(word):
                break
            if int(word[site-lo]) != bit(12 + site):
                return site
        raise AssertionError("missing edge")
    x, a = divmod(-44-edge(-1), 286)
    y, b = divmod(edge(1)-14, 143)
    if a or b:
        raise AssertionError("wrong edge phase")
    return State(0, tuple(map(int, tree(x) + right(y))))


@dataclass(frozen=True)
class Trial:
    backend: str
    emptied: int | None
    first: int | None
    through: int
    released: int | None
    snapshots: int


def replay(i, j, backend="auto"):
    """Use ordinary rows first. Switch the sole disputed bit in two extra runs."""
    z = encode(i, j)
    rows, empty = status(i, j)
    stop = 286*j+26
    through = stop + 32
    count = min(i, j)+1
    windows = [(t, -2, 6) for t in range(through+1)]
    lo = -44-286*i
    spans = [(286*n, lo, 15+143*j-lo) for n in range(count)]
    name, observed = sample(z, windows, backend)
    for n, raw in enumerate(sample(z, spans, backend)[1]):
        if decode(raw, lo) != rows[n+2][1]:
            raise AssertionError("wrong compressed source FIFO")
        if observed[286*n+26][3] != str(int(n == j)):
            raise AssertionError("right test")
        if n < j and observed[286*n+53][5] != str(int(n != i)):
            raise AssertionError("left test")

    def first(values):
        return next((k for k, w in enumerate(values) if w.startswith("0011")), None)

    hit = first(observed)
    if hit != (None if empty is None else stop):
        raise AssertionError("source and physical outcome disagree")
    released = None
    if i < j:
        u = companion(j)
        lone, done = status(None, j)
        together, alone = rows[i+2][1], lone[i+2][1]
        if done is None or together != State(0, (3,)*4 + alone.ones):
            raise AssertionError("incorrect source prefix")
        t = 286*i + 55
        extent = [(t, lo, 15+143*j-lo)]
        a, b = (sample(r, extent, backend)[1][0] for r in (z, u))
        if [lo+k for k, (x, y) in enumerate(zip(a, b)) if x != y] != [11]:
            raise AssertionError("unexpected discrepancy")
        ordinary = sample(u, windows, backend)[1]
        altered = sample(z, windows, backend, flip=(t, 11))[1]
        vetoed = sample(u, windows, backend, flip=(t, 11))[1]
        if altered[t+1:] != ordinary[t+1:] or vetoed[t+1:] != observed[t+1:]:
            raise AssertionError("edited continuation")
        released = first(altered)
        if released != stop or first(vetoed) is not None:
            raise AssertionError("unexpected alarm")
    return Trial(name, empty, hit, through, released, count)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("i", type=int)
    parser.add_argument("j", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.i, args.j, args.backend))
