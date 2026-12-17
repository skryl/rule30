"""Thirteen ticks per binary command, using only two period-533 defects."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.crest_split.compass_bell_crest_split import C, D, G, MARK, P, Q, U
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary
from research.watch_head_canal.compare.watch_head_canal_compare import encode as panel


V = "0"*10+"1"+"0"*7
W = "0"*16+"10"
N = "0"*11+"1"+"0"*24
X = "0"*7+"1"+"0"*28
OUTPUT = {24: C, 1: G, 20: U, 3: D, 15: D, 4: P+Q, 5: Q+P,
          11: N, 29: N, 10: N, 34: N, 28: V, 16: W}
TABLE = Program(tuple(OUTPUT.get(i, "") for i in range(36)))


def epoch(h):
    return 15+36*sum(3**(h-i)+2*2**h+2**i for i in range(h))


def offset(h):
    value = 1
    for i in range(h):
        value = max(epoch(i+1)//129+1, value+2**i+1)
    return value


def port(h, m):
    return 12*(offset(h)+m)


def seed(h, m, n):
    if h < 1 or not 0 <= m < 2**h or not 0 <= n <= 2**h:
        raise ValueError("invalid clock or operands")
    pad = 43*(offset(h)+m)-epoch(h)//36
    return C*3**h+U*m+D*n+N*(2**h-n)+V*n+N*(2**h-m)+W*m+G*3**h+P+X*pad


def counts(w):
    """Ignore all bits outside the three input projections."""
    binary(w)
    height, clocks = 0, w[::6].count("1")
    while clocks > 1:
        height, clocks = height+1, clocks//3
    return height, w[2::6].count("1"), w[3::6].count("1")


def encode(w):
    h, m, n = counts(w)
    return panel("gt", port(h, n), port(h, m))


def heads(w, count):
    queue = deque(binary(w))
    for j in range(count):
        yield queue[0], len(queue)
        if queue.popleft() == "1":
            queue.extend(TABLE.rules[j % 36])


@dataclass(frozen=True)
class Result:
    backend: str
    test: int
    visits: int
    queue: int
    alarm: int | None
    through: int


def replay(h, m, n, *, extra=180, edit=False, backend="auto"):
    """Observe the whole 01 detector trace. Optionally flip the final gate separately."""
    if extra < 0:
        raise ValueError("negative extra commands")
    w = seed(h, m, n)
    row = encode(w)
    test = 15+129*port(h, m)
    stop = test+extra
    through = 13*stop+11
    flip = (13*test+10, 2) if edit else None
    engine, trace = sample(row, [(t, 0, 3) for t in range(through+1)], backend, flip=flip)
    first = next((t for t, value in enumerate(trace) if value[:2] == "01"), None)
    visits = 0
    for j, (bit, size) in enumerate(heads(w, stop+1)):
        if j % 36 != MARK:
            continue
        visits += 1
        k = 13*j+10
        if trace[k] != "00"+bit:
            raise AssertionError((j, k, trace[k], bit))
        if edit and j == test:
            if (trace[k+1][:2] == "01") != (bit == "0"):
                raise AssertionError((j, k, trace[k:k+2]))
            break
        if trace[k+1][:2] != "0"+bit:
            raise AssertionError((j, k, trace[k:k+2]))
        if bit == "1":
            if first != k+1 or j != test:
                raise AssertionError((j, first, test))
            break
    if not edit and first != (13*test+11 if m < n else None):
        raise AssertionError((m, n, first, test))
    return Result(engine, test, visits, size, first, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("h", "m", "n"):
        parser.add_argument(key, type=int)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
