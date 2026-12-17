"""Read 01 at sites 7 and 8 on every ordinary tick of a Ribbon installation."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.compass_queue.flare.compass_queue_flare import site
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Result:
    backend: str
    inner: int | None
    triple: int | None
    pair: int | None
    edge: int | None
    alarm: int | None


def free(suffix="", n=0, right="0"):
    """The bit at site(n)+8 is already free."""
    return Row("00011110"+binary(suffix), site(n), LEFT, right)


def scan(row, ticks, n=0, backend="auto"):
    if ticks < 10:
        raise ValueError("include at least one full wait")
    a = site(n)
    mode, rows = sample(row, [(t, -2, a+11) for t in range(ticks+1)], backend)

    def first(test):
        return next((t for t, r in enumerate(rows) if test(r)), None)

    inner = first(lambda r: r[a+6:] == "11101")
    triple = first(lambda r: r[a+6:a+9] == "010")
    pair = first(lambda r: r[a+1]+r[a+7] == "11")
    edge = first(lambda r: r[a:a+2] == "01")
    alarm = first(lambda r: r[:4] == "0011")

    def later(delay):
        return None if inner is None or inner+delay > ticks else inner+delay

    if (triple, pair, edge, alarm) != (later(5), later(5), later(15), later(29+26*n)):
        raise AssertionError(("first observations", inner, triple, pair, edge, alarm))
    if any({r[i] for r in rows[:11]} != {"0", "1"} for i in (a, a+1)):
        raise AssertionError("one cell also distinguishes the launch")
    return Result(mode, inner, triple, pair, edge, alarm)


def replay(w, backend="auto"):
    """Check the continuous alarm before executing the literal cyclic tag tape."""
    count = len(w)+3
    actual = scan(ribbon.board(w), 40+286*count, backend=backend)
    mark, heads = ribbon.source(w, count)
    times = [286*k+11 for k in range(len(heads))]
    windows = [(t+offset, i, n) for t in times
               for offset, i, n in [(0, 17, 1), (11, 12, 1), (15, 7, 2)]]
    _, values = sample(ribbon.board(w), windows, backend)
    for k, bit in enumerate(heads):
        if values[3*k:3*k+3] != [bit, str(1-int(bit)), "0"+bit]:
            raise AssertionError(("live head", k, values[3*k:3*k+3], bit))
    if actual.edge != (None if mark is None else 286*(mark//3)+26*(mark % 3)):
        raise AssertionError(("command", w, mark, actual))
    return mark, actual


def diagnostic(w, k, backend="auto"):
    """Compare single-site changes after the chosen live command."""
    if k < 0:
        raise ValueError("negative contact")
    _, heads = ribbon.source(w, k+1)
    if len(heads) <= k:
        raise ValueError("already reported")
    row = ribbon.board(w)
    t = 286*k+11
    windows = [(s, 7, 2) for s in range(t, t+26)]
    results = []
    for edit in [None, (t, 17), (t+11, 12)]:
        _, obs = sample(row, windows, backend, flip=edit)
        results.append(next((t+i for i, bits in enumerate(obs) if bits == "01"), None))
    if results != ([t+15, None, None] if heads[k] == "1" else [None, t+15, t+15]):
        raise AssertionError(("single-site changes", results))
    return tuple(results)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="1011010")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tape, args.backend))
