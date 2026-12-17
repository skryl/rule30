"""A twelve-value cyclic tag counter with a quiet pending alarm and retries."""

from argparse import ArgumentParser
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile
from research.tag_relay_apex.launch.tag_relay_apex_launch import pulse

VALUES = (12, 11, 1, 13, 2, 15, 6, 7, 8, 0, 9, 4, 5, 10, 14, 3)
TAPS = (34, 33, 154, 258)
PROBES = tuple(88+303*j for j in range(486))
APPEND = {"D": "1"*12, "H": "0"+"1"*12, "I": "10"+"1"*12}


def fields(packet):
    return (sum(int(packet[j]) << b for b, j in enumerate(TAPS)),
            packet[4] == "1", packet[32:36] == "0110")


def update(op, t, v, *, permit=True):
    """The mask controls only transmission, preserving the pending state."""
    if op not in APPEND or t not in range(13) or v not in range(16):
        raise ValueError("expected D/H/I, cursor 0..12 and a four-bit label")
    if v in (13, 15) or t == 12 and v == 0:
        return 15 if permit else 13
    if v == 14:
        return 11
    if t == 0:
        if op == "D":
            return (v+11) % 13
        z = v+int(op == "I")
        return 14 if z == 0 else 12 if z == 1 else z-2
    if v == 0:
        return 12
    return 14 if v == 12 and (t == 12 or op != "D") else v-1


def table(op, t, permit):
    return tuple(VALUES.index(update(op, t, v, permit=permit)) for v in VALUES)


def source(w, op, t):
    return w[1:] + (APPEND[op] if t == 0 and w.startswith("1") else "")


def detector(column):
    """Search without command boundaries. Incomplete windows do not match."""
    t = column.find("0111001")
    while t >= 0 and t+PROBES[-1] < len(column):
        if all(column[t+j] == "1" for j in PROBES):
            yield t
        t = column.find("0111001", t+1)


def replay(value=0, skipped=2, backend="auto"):
    """Start just before the last pop of D. Then issue I, hiding early attempts."""
    if value not in range(12) or skipped not in range(12):
        raise ValueError("expected an initial value and a skip count in 0..11")
    commands = [("D", 12, skipped == 0)]
    commands += [("I", t, t+1 >= skipped) for t in range(skipped)]
    future = ""
    # The last command supplies the next launch and its protected sensor prefix.
    for op, t, gate in reversed(commands + [("I", skipped, True)]):
        code = compile(table(op, t, gate))
        row = board(code, VALUES.index(value), future, right="1010", backend=backend)
        future = row.data[:-WIDTHS[VALUES.index(value)]]
    windows = []
    labels = [value]
    for op, t, gate in commands:
        labels.append(update(op, t, labels[-1], permit=gate))
    for k, v in enumerate(labels):
        s = k*FULL_COST
        windows.extend(((s, 0, WIDTHS[VALUES.index(v)]), (s+662, -645, 400)))
        windows.extend((s+2109+j, -884, 1) for j in (*range(7), *PROBES))
    name, data = sample(row, windows, backend)
    for k, v in enumerate(labels):
        j = k*(9+len(PROBES))
        i = VALUES.index(v)
        if data[j] != word(PHASES[i], WIDTHS[i]) or data[j+1] != pulse(i):
            raise AssertionError(("handoff", k, v))
        if fields(data[j+1]) != (v, v == 14, v == 15):
            raise AssertionError(("display", k, v))
        mark = "".join(data[j+2:j+9])
        high = all(s == "1" for s in data[j+9:j+9+len(PROBES)])
        if (mark == "0111001" and high) != (v == 15) or (mark[-1] == "1") != (v == 15):
            raise AssertionError(("signal", k, v))
    return name, labels


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--value", type=int, default=0)
    cli.add_argument("--skip", type=int, default=2)
    args = cli.parse_args()
    method, visits = replay(args.value, args.skip)
    print(method)
    print("tick      label   flag   high")
    for n, v in enumerate(visits):
        print(f"{n*FULL_COST:8}  {v:5}   {pulse(VALUES.index(v))[32:36]}   {int(v == 15)}")
