"""One active gate and two independent positive Tern contacts in Rule 30."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import bits
from research.penta.print.penta_print import PACKETS, SLOTS
from research.queue_dial.quint.queue_dial_quint import PHASE
from research.queue_dial.seesaw.queue_dial_seesaw import HEAD
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


SPIN = ((19, 140453),)
SEND = ((19, 153066),)+2*SPIN


def load(w):
    return tuple((19, q) for c in w for q in SLOTS[int(c)])


OPS = HEAD+SPIN+load("1")+SEND+load("0100010")+2*SPIN


def dates(size, visit):
    if size < 2 or size % 2 or visit < 0:
        raise ValueError("positive even size and nonnegative visit required")
    return tuple((33*visit+11*i+2, 33*(size+3*visit+i)) for i in range(3))


@lru_cache(maxsize=4)
def medium(steps, backend="auto"):
    if steps < 1:
        raise ValueError("positive step count required")
    high = 0
    for width, op in OPS*steps:
        high = _evolve((high << width) | op, 13)
    return inverse(429*steps, bits(high, 627*steps), backend)


def board(a, b, steps, backend="auto"):
    """Begin thirteen ticks before the first admission."""
    west = medium(steps, backend)
    return Row(west+bits(PACKETS[PHASE[a][a ^ b]], 8), -len(west))


def windows(stage):
    t, i = 429*stage+13, -198*stage-7
    return [(t, i, 1), (t, i+3, 1),
            (t+7, i+1, 1), (t+8, i, 1),
            (t+85, i-35, 1), (t+86, i-36, 1)]


def trace(a, b, steps, altered=(), backend="auto"):
    """The native runner samples each row before any diagnostic flip."""
    if any(j < 0 or j >= steps for j in altered):
        raise ValueError("selected edit outside the cone")
    x = board(a, b, steps, backend)
    taps = [w for j in range(steps) for w in windows(j)]
    flips = [windows(j)[-1][:2] for j in altered]
    mode, cells = sample(x, taps, backend, flips=flips)
    rows = []
    for j in range(steps):
        values = tuple(map(int, cells[6*j:6*j+6]))
        gate = a & (1-b)
        if values != (a, 1-(a ^ b), 1-gate, gate, 1-a, a):
            raise AssertionError((j, values, a, b))
        rows.append(values)
        a, b = b, a ^ (altered.count(j) % 2)
    return mode, rows


def replay(size, visit, a, b, backend="auto"):
    links = dates(size, visit)
    first = 3*visit
    steps = links[-1][1]//11+1
    mode, rows = trace(a, b, steps, backend=backend)
    send = "".join(str(rows[(k-2)//11][-1]) for k, _ in links)
    results = []
    for toggles in ((), (first,), (first+1,), (first+2,), (first, first+1)):
        data = trace(a, b, steps, toggles, mode)[1] if toggles else rows
        receive = "".join(str(data[m//11][0]) for _, m in links)
        compare = "".join(str(data[m//11][3]) for _, m in links)
        expected = "".join(str(int(c) ^ (sum((j-first) % 2 == r % 2 for j in toggles) % 2))
                           for r, c in enumerate(send))
        if receive != expected:
            raise AssertionError((toggles, receive, expected))
        results.append((receive, compare))
    return mode, send, results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs="?", default=10)
    parser.add_argument("visit", type=int, nargs="?", default=1)
    args = parser.parse_args()
    print("sender and receiver blocks", dates(args.size, args.visit))
    print("a b mode sent (input, gate) for no edit, 0, 1, 2 and 0+1")
    for a, b in product(range(2), repeat=2):
        mode, sent, rows = replay(args.size, args.visit, a, b)
        print(a, b, mode, sent, *rows)
