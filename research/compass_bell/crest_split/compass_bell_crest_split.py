"""Compare a marked binary cyclic tag run to a fixed pair of Rule 30 cells."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, STONE
from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import rail
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary


C, G, U, D, P, Q = ("0"*i+"1"+"0"*(k-i-1) for i, k in enumerate((12, 24, 18, 18, 36, 36)))
MARK = 15
TABLE = Program(tuple(
    (C if k == 4 else "", G if k == 0 else "", U if k % 2 else "",
     "" if k % 2 else D, P+Q, Q+P)[r] for k in range(6) for r in range(6)
))


def seed(h, m, n):
    if h < 0 or not 0 <= m < 2**h or not 0 <= n <= 2**h:
        raise ValueError("invalid clock or operands")
    return C*3**h+U*m+D*n+U*n+D*m+G*3**h+P


def decode(w):
    binary(w)
    height, clocks = 0, w[::6].count("1")
    while clocks > 1:
        height, clocks = height+1, clocks//3
    cut = w[3::6].find("1")
    total = w[2::6].count("1")
    first = total if cut < 0 else w[2::6][:cut].count("1")
    pair = height, first, total-first
    if seed(*pair) != w:
        raise ValueError("invalid raw tape")
    return pair


def base(h):
    cap = 15+36*sum(3**(h-i)+2*2**h+2**i for i in range(h))
    return cap//10+1


def end(h):
    limit = [base(i)+2**i for i in range(h+1)]
    return 100*(h+1+2*sum(limit)-limit[-1])


def deadline(h, k):
    return 70*(base(h)+k)


def encode(w):
    h, m, n = decode(w)
    west = rail(deadline(h, n))
    east = PERIOD
    right = east*(base(h)+m)+STONE
    return Row(west+right.ljust(end(h)-1, "0")+"1", 1-len(west), "10")


def date(h, m, n):
    """Used only for the passive command correspondence."""
    k = 15
    for i in range(h):
        k += 36*(3**(h-i)+m+n+2**i)
        m, n = m//2, (n+1-m % 2)//2
    return k


def time(j, k, arrival):
    return 0 if not j else 7*j+2 if j < k else arrival+7*(j-k)


@dataclass(frozen=True)
class Result:
    backend: str
    commands: int
    alarm: int | None
    through: int
    queue: int
    visits: int


def replay(h, m, n, extra=180, backend="auto"):
    if extra < 0:
        raise ValueError("negative extra commands")
    w = seed(h, m, n)
    row = encode(w)
    k = date(h, m, n)
    t = deadline(h, m)
    through = t+7*extra
    device, trace = sample(row, [(i, -1, 4) for i in range(through+1)], backend)
    first = next((i for i, x in enumerate(trace) if x[1:3] == "01"), None)
    queue, visits = deque(w), 0
    for j in range(k+extra+1):
        i = time(j, k, t)
        bit = queue[0]
        if j % 36 == MARK:
            visits += 1
            if bit != trace[i][0] or bit != trace[i-1][0]:
                raise AssertionError((j, bit, trace[i-1], trace[i]))
            if bit == "1":
                if first != i:
                    raise AssertionError((j, i, first))
                break
        if queue.popleft() == "1":
            queue.extend(TABLE.rules[j % 36])
    else:
        if first is not None:
            raise AssertionError((j, first))
    if first != (t if m < n else None):
        raise AssertionError((m, n, first, t))
    return Result(device, j, first, through, len(queue), visits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("h", "m", "n"):
        parser.add_argument(key, type=int)
    print(replay(**vars(parser.parse_args())))
