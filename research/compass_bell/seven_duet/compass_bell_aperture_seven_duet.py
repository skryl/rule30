"""Send two literal inputs to an adjacent XNOR and copy, then read any table."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass_bell.seven.compass_bell_aperture_seven import WALL
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD
from research.compass_bell.seven_feedback.compass_bell_aperture_seven_pair import evaluate
from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import TABLE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PROGRAMS = (
    0x1ff2ff4891205, 0x1efed7fafeee5, 0x15ebff76f0505, 0x1f6d2fd5c5f05,
    0x12c7dd36d7f05, 0x0f5be35ffef85, 0x0917ff3bd0be5, 0x0cbf957e57205,
    0x1cbf957e57205, 0x1917ff3bd0be5, 0x1f5be35ffef85, 0x1ec7dd36d7f05,
    0x0f6d2fd5c5f05, 0x05fdf7cfbc505, 0x0efed7fafeee5, 0x1bfaff4891205,
)


def read_time(n):
    if n < 0:
        raise ValueError("negative distance")
    return 726+70*n


def patch(a, b):
    data = list(f"{0x1fb80d:022b}"[::-1])
    data[1], data[14] = str(int(a)), str(int(b))
    return "".join(data)


def flight(n, a, b):
    return Row(patch(a, b), 15*n+106, WALL, PERIOD[7:]+PERIOD[:7])


def natural(n, a, b, backend="auto"):
    t = read_time(n)
    end = (784, 770, 763, 882)[a+2*b]+70*n
    queries = [(j, 0, 2) for j in range(end+1)]
    queries.insert(t+1, (t, 15, 2))
    _, values = sample(flight(n, a, b), queries, backend)
    pair = tuple(map(int, values.pop(t+1)))
    if pair != (a == b, a) or values.index("01") != end:
        raise AssertionError((n, a, b, pair))
    return pair, end


@lru_cache(maxsize=16)
def control(n, gate):
    if gate not in range(16):
        raise ValueError("expected a four-bit truth table")
    pulses = [int(i % 7 != 0) for i in range(read_time(n))]
    pulses.extend((PROGRAMS[gate] >> i) & 1 for i in range(49))
    pulses.append(0)
    size = 6*len(pulses)
    data = bytearray([85])*((size+7)//8)
    for q in reversed(pulses):
        for i in range(len(data)):
            q, data[i] = TABLE[q][data[i]]
    return "".join(f"{x:08b}"[::-1] for x in data)[:size][::-1]


def encode(n, gate, a, b):
    rail = control(n, gate)
    right = list(PERIOD*(n+71))
    p = 15*n+105
    right[p:p+22] = patch(a, b)
    return Row(rail+"".join(right[:15*n+1052]), 1-len(rail), "10", PERIOD[2:]+PERIOD[:2])


def compile_table(code):
    """Move a literal-input truth table onto the computed pair."""
    if code not in range(16):
        raise ValueError("expected a four-bit truth table")
    return sum(evaluate(code, v, int(u == v)) << (u+2*v)
               for u, v in product(range(2), repeat=2))


def replay(n, gate, a, b, backend="auto"):
    row = encode(n, gate, a, b)
    t = read_time(n)
    windows = [(j, 0, 2) for j in range(t+65)]
    windows.insert(t+1, (t, -64, 130))
    _, values = sample(row, windows, backend)
    snapshot = values.pop(t+1)
    pair = (int(snapshot[79]), int(snapshot[80]))
    if pair != (int(a == b), int(a)) or "01" in values[:t]:
        raise AssertionError(("wrong entrance", n, gate, a, b))
    first = next((j for j, s in enumerate(values) if s == "01"), None)
    for u, v in product(range(2), repeat=2):
        data = list(snapshot)
        data[79], data[80] = str(u), str(v)
        edited = Row("".join(data), -64)
        # The 130-site snapshot contains the full cone for all 65 samples.
        report = ["".join(map(str, pair)) for pair in edited.cone(0, 1, 64)]
        if (u, v) == pair and report != values[t:]:
            raise AssertionError("unedited cone disagrees with full run")
        saw = next((j for j, s in enumerate(report) if s == "01"), None)
        if saw != (49 if evaluate(gate, u, v) else None):
            raise AssertionError((n, gate, a, b, u, v, saw))
    return pair, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--gate", type=lambda x: int(x, 0))
    args = parser.parse_args()
    for op in range(16) if args.gate is None else [args.gate]:
        print(f"{op:x}", [replay(args.n, op, a, b) for a, b in product(range(2), repeat=2)])
