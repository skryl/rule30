"""Run the 36-phase Split program and independently watch two Rule 30 cells."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.crest_split.compass_bell_crest_split import MARK, TABLE, date, decode, seed
from research.general.orbits.orbits import sample
from research.watch_head_canal.compare.watch_head_canal_compare import encode as two_defects


def reserve(h):
    fuel = 15 + 36 * sum(3**(h-i) + 2*2**h + 2**i for i in range(h))
    return fuel//129 + 1


def offset(h):
    k = reserve(0)
    for i in range(h):
        k = max(k+2**i+1, reserve(i+1))
    return k


def encode(w):
    h, m, n = decode(w)
    k = offset(h)
    return two_defects("gt", k+n, k+m)


def time(j, k, arrival):
    """For the external comparison against the source trace only."""
    return 0 if not j else 13*j+11 if j < k else arrival+13*(j-k)


@dataclass(frozen=True)
class Result:
    backend: str
    commands: int
    alarm: int | None
    through: int
    queue: int
    visits: int
    candidate: int


def replay(h, m, n, extra=144, backend="auto"):
    if extra < 0:
        raise ValueError("negative extra commands")
    w = seed(h, m, n)
    row = encode(w)
    arrival = 206+1677*(offset(h)+m)
    through = arrival+13*extra
    engine, trace = sample(row, [(i, 0, 3) for i in range(through+1)], backend)
    first = next((i for i, x in enumerate(trace) if x[:2] == "01"), None)
    k = date(h, m, n)
    queue, visits = deque(w), 0
    for j in range(k+extra+1):
        i = time(j, k, arrival)
        bit = queue[0]
        if j % 36 == MARK:
            visits += 1
            if trace[i-1] != "00"+bit or trace[i][:2] != "0"+bit:
                raise AssertionError((j, i, bit, trace[i-1], trace[i]))
            if bit == "1":
                if first != i:
                    raise AssertionError((j, i, first))
                break
        if queue.popleft() == "1":
            queue.extend(TABLE.rules[j % 36])
    else:
        if first is not None:
            raise AssertionError((j, first))
    if first != (arrival if m < n else None):
        raise AssertionError((m, n, arrival, first))
    return Result(engine, j, first, through, len(queue), visits, arrival)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("h", "m", "n"):
        parser.add_argument(key, type=int)
    print(replay(**vars(parser.parse_args())))
