"""A genuine eight-phase parity check, regenerated on every source pass."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.crest_borrow.compass_bell_crest_borrow import suffix
from research.hidden_tile.restart.hidden_tile_restart import MARKER, WORDS, _plant, _stage, _stripe
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row, binary

U, D = "1000", "0010"
S, P, Q = "01000000", "00010000", "00000001"
TABLE = Program(("", S, D, P+Q, U, "", "", Q+P))
MARK = 5
PERIOD = 41069
IDLE = (0, 0)


def seed(pairs):
    if any(min(m, n) < 0 for m, n in pairs):
        raise ValueError("expected nonnegative tallies")
    return "".join(U*m+D*n+S+U*n+D*m for m, n in pairs)+P


def parse(w):
    binary(w)
    out = []
    while w:
        m = n = i = 0
        while w[i:i+4] in (U, D):
            m += w[i:i+4] == U
            n += w[i:i+4] == D
            i += 4
        if w[i:i+8] != S:
            break
        out.append((m, n))
        w = w[2*i+8:]
    return out


def script(w):
    pairs = parse(w)
    depth = max(1, sum(m+n for m, n in pairs).bit_length())
    for i in range(depth):
        for m, n in pairs:
            before = (m >> i)+(n >> i)
            yield from [IDLE]*before
            yield (m >> i & 1, n >> i & 1)
            yield from [IDLE]*(before+1)
        yield from [IDLE]*(2 << i)


def stages(w):
    ops = list(script(w))+[IDLE]
    r = Row(_stripe(-22, -3), -22, "01", WORDS[0])
    for a, b in reversed(ops):
        cell = _stage(1, str(a)+str(1-b), 1)
        r = _plant(cell, r).row
        yield r


def encode(w):
    for r in stages(w):
        pass
    if r.start+len(r.data) != 3760:
        raise AssertionError("wrong finite boundary")
    return Row(r.data+suffix(w, 3760), r.start, "01", "0")


def tick(j):
    return PERIOD*(j//4)+(0, 22644, 24021, 32545)[j % 4]


def heads(w, commands):
    q = deque(binary(w))
    for j in range(commands):
        yield q[0], len(q)
        if q.popleft() == "1":
            q.extend(TABLE.rules[j % 8])


def source(w, commands):
    return next((j for j, (bit, _) in enumerate(heads(w, commands))
                 if j % 8 == MARK and bit == "1"), None)


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    records: int
    command: int | None
    first: int | None
    handoffs: int
    through: int


def replay(pairs, *, backend="auto"):
    w = seed(pairs)
    records = list(script(w))
    r = encode(w)
    size = 100344+164276*len(records)+2*len(w)
    if len(r.data) != size:
        raise AssertionError(("wrong patch size", len(r.data), size))
    # Evaluate the literal binary tag table independently of the physical plant.
    command = source(w, 4*len(records)+1)
    index = next((i for i, (a, b) in enumerate(records) if a != b), None)
    expected = None
    if index is not None:
        if command != 4*index+1:
            raise AssertionError((command, index))
        expected = tick(command)+1376*records[index][0]
    elif command is not None:
        raise AssertionError(("unexpected source mark", command))
    through = PERIOD*len(records)+24140+68
    machine, hit = first(r, MARKER, through, backend, site=-11)
    if hit != expected:
        raise AssertionError(("wrong stationary report", hit, expected))
    # Check complete payloads at each reached physical record, without
    # reconstructing the orbit from the individually prepared stages.
    count = (len(records) if index is None else index)+1
    windows = [(PERIOD*i, -21330, 24840) for i in range(count)]
    _, seen = sample(r, windows, backend)
    from research.hidden_tile.balance.hidden_tile_balance import BLOCKS
    for i, (data, (a, b)) in enumerate(zip(seen, records+[IDLE])):
        if data != BLOCKS[1-b]+BLOCKS[a]+BLOCKS[0]:
            raise AssertionError(("incorrect reached packets", i))
    return Result(machine, size, len(records), command, hit, count-1, through)


def diagnostic(pairs, *, backend="auto"):
    """Clear site -2 exactly sixteen ticks before a late report."""
    w = seed(pairs)
    records = list(script(w))
    tests = [i for i, (a, b) in enumerate(records) if a != b]
    if not tests or records[tests[0]] != (1, 0):
        raise ValueError("requires a late first report")
    change = PERIOD*tests[0]+24004
    expected = None
    if len(tests) > 1:
        i = tests[1]
        expected = PERIOD*i+22644+1376*records[i][0]
    r = encode(w)
    through = PERIOD*len(records)+24140+68
    _, high = sample(r, [(change, -2, 1)], backend)
    if high[0] != "1":
        raise AssertionError(("wrong control bit", high))
    _, hit = first(r, MARKER, through, backend, site=-11, flip=(change, -2))
    if hit != expected:
        raise AssertionError(("wrong replacement report", hit, expected))
    return change, hit, through


def _pair(arg):
    a, b = arg.split(",")
    return int(a), int(b)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", type=_pair)
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
