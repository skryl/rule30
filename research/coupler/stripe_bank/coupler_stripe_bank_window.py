"""Two literal inputs and the 44-tick passage between the first two clock taps."""
from itertools import product

from research.coupler.stripe_bank.coupler_stripe_bank_link import bank
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PAIRS = tuple(product(range(2), repeat=2))


def initial(q, r, *, pins=False):
    """Set up a clock pair, or a common word with only sites 30 and 118 free."""
    if (q, r) not in PAIRS:
        raise ValueError("two bits required")
    t = 160 if q or pins else 164
    v = list(bank.reference(119, t))[-1]
    data = list(f"{v:0119b}"[::-1])
    data[29], data[117] = str(q), str(r)
    return Row("".join(data), 1, left=bank.WEST)


def trace(row, through, backend="auto"):
    """Return low, upper guard, high, and eastern copy on each tick."""
    windows = []
    for t in range(through+1):
        windows.extend([(t, 30-t, 2), (t, 117-t, 3), (t, 118+t, 2)])
    engine, data = sample(row, windows, backend)
    records = []
    for t in range(through+1):
        low, high, east = data[3*t:3*t+3]
        if low[1] != "1" or east[1] != "1":
            raise AssertionError(("missing guard", t))
        records.append(tuple(map(int, low[0]+high[:2]+east[0])))
    return engine, records


def paired(through=256, backend="auto"):
    """Track all four preparations simultaneously over every 44-tick interval."""
    if through < 44:
        raise ValueError("need at least 44 ticks")
    items = [trace(initial(q, r), through, backend) for q, r in PAIRS]
    signs = []
    for t in range(through-43):
        inputs, outputs, phases = set(), set(), set()
        for _, data in items:
            q, guard, r, _ = data[t]
            p, stop, s, _ = data[t+44]
            if guard or stop or q == p:
                raise AssertionError(("not a clock pair", t))
            inputs.add((q, r))
            outputs.add((q, s))
            phases.add(q ^ r ^ s)
        if len(inputs) != 4 or len(outputs) != 4 or len(phases) != 1:
            raise AssertionError(("failed independence", t))
        signs.append(phases.pop())
    return items[0][0], "".join(map(str, signs))


def controlled(through=4096, backend="auto"):
    """The four rows have identical initial cells except the two inputs."""
    if through < 45:
        raise ValueError("need at least 45 ticks")
    result = {}
    for q, r in PAIRS:
        row = initial(q, r, pins=True)
        engine, data = trace(row, through, backend)
        if data[44][1:3] != (1-q, r ^ (1-q)) or data[45][2] != q & (1-r):
            raise AssertionError(("conditional operation", q, r))
        for t, (a, _, b, east) in enumerate(data):
            if east != r ^ (t & 1):
                raise AssertionError(("eastern copy", t))
            if t >= 4 and a == data[t-4][0]:
                raise AssertionError(("lower clock", t))
            if q and t >= 8 and b == data[t-8][2]:
                raise AssertionError(("upper clock", t))
        result[q, r] = data
    for t in range(through+1):
        for q in range(2):
            different = result[q, 0][t][2] != result[q, 1][t][2]
            if different != (t <= 44 or q == 1):
                raise AssertionError(("western visibility", t, q))
    return engine, result


if __name__ == "__main__":
    print("Clock pair", paired(75))
    name, records = controlled()
    for (a, b), frames in records.items():
        print(name, a, b, frames[44], frames[45])
