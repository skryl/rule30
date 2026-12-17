"""A public schedule with two fixed literal tape probes per comparison."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_borrow.compass_bell_crest_borrow import suffix
from research.compass_bell.crest_fold.compass_bell_crest_fold import IDLE, PERIOD, D, U, S, P, source
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS
from research.hidden_tile.restart.hidden_tile_restart import MARKER, WORDS, _plant, _stage, _stripe
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def depth(h):
    return (4 << h)-2


def stride(h):
    return 2*depth(h)+2 if h else 5


def core(h, opposite, left, m):
    if not h:
        return "01"
    child = core(h-1, opposite, left, m//2)
    lane = "".join(b+b for b in child)
    if len(child) % 2 == 0:
        lane = "10"+lane if opposite else lane+"10"
    if (m % 2) ^ opposite:
        lane = lane+"1" if left else "0"+lane
    return lane


def side(h, g, m, n):
    bits = core(h, g, True, m)+core(h, g, False, n)
    return "".join(U if b == "1" else D for b in bits)


def seed(h, pairs):
    if h < 0 or any(min(m, n) < 0 or max(m, n) >= 2**h for m, n in pairs):
        raise ValueError("expected pairs of unsigned h-bit operands")
    words = (side(h, False, m, n)+S+side(h, True, m, n) for m, n in pairs)
    return "0"*(8*h)+"".join(words)+P


def shape(w):
    binary(w)
    h = (len(w)-len(w.lstrip("0")))//8
    return h, (len(w)-8*h)//(8*stride(h))


def layout(h, count):
    """Yield (comparison slot, first input address, complemented address)."""
    start = h
    for j in range(h):
        offset = (4 << h)-(1 << j)-1
        for i in range(count):
            a = 8*(h+stride(h)*i)
            b = a+8*stride(h)
            yield start+depth(h-j), a+4*offset, b-2-4*offset
            start += stride(h-j)
        start += 1 << j


def length(h, count):
    if count == 0:
        return 0
    return h+((1 << h)-1)+count*sum(stride(i) for i in range(1, h+1))


def script(w):
    h, n = shape(w)
    records = [IDLE]*length(h, n)
    for k, a, b in layout(h, n):
        records[k] = int(w[a]), 1-int(w[b])
    return records


def encode(w):
    r = Row(_stripe(-22, -3), -22, "01", WORDS[0])
    for a, b in reversed(script(w)+[IDLE]):
        r = _plant(_stage(1, str(a)+str(1-b), 1), r).row
    return Row(r.data+suffix(w, 3760), r.start, "01", "0")


def tick(j):
    return PERIOD*(j//8)+(0, 4500, 9000, 13500, 18000, 22644, 24021, 32545)[j % 8]


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    records: int
    command: int | None
    first: int | None
    through: int
    diagnostic: tuple[int, int | None] | None


def replay(h, pairs, *, backend="auto", diagnostic=False):
    w = seed(h, pairs)
    r = encode(w)
    records = script(w)
    size = 100344+164276*len(records)+2*len(w)
    if len(r.data) != size:
        raise AssertionError(("wrong patch size", len(r.data), size))
    command = source(w, 8*len(records)+1)
    tests = [i for i, (a, b) in enumerate(records) if a != b]
    def alarm(i):
        return tick(8*i+5)+1376*records[i][0]
    if command != (8*tests[0]+5 if tests else None):
        raise AssertionError((command, tests))
    expected = alarm(tests[0]) if tests else None
    through = PERIOD*len(records)+24140+68
    machine, hit = first(r, MARKER, through, backend, site=-11)
    if hit != expected:
        raise AssertionError(("wrong stationary report", hit, expected))
    reached = tests[0] if tests else len(records)
    windows = [(PERIOD*i, -21330, 24840) for i in range(reached+1)]
    _, seen = sample(r, windows, backend)
    for i, (data, (a, b)) in enumerate(zip(seen, records+[IDLE])):
        if data != BLOCKS[1-b]+BLOCKS[a]+BLOCKS[0]:
            raise AssertionError(("incorrect reached packets", i))
    edit = None
    if diagnostic:
        if not tests or records[tests[0]] != (1, 0):
            raise ValueError("requires a late first report")
        change = hit-16
        _, control = sample(r, [(change, -2, 1)], backend)
        if control != ["1"]:
            raise AssertionError(("wrong control bit", control))
        _, new = first(r, MARKER, through, backend, site=-11, flip=(change, -2))
        if new != (alarm(tests[1]) if len(tests) > 1 else None):
            raise AssertionError(("wrong replacement report", new, tests))
        edit = change, new
    return Result(machine, size, len(records), command, hit, through, edit)


def _pair(arg):
    a, b = arg.split(",")
    return int(a), int(b)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("pairs", nargs="*", type=_pair)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    print(replay(**vars(parser.parse_args())))
