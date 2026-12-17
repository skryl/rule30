"""A physical affine return along one sparse chain on the 54-block nine-way grid."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, commands, tables
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import STOCK
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import (
    ENDINGS, MUX, START, WIDTH, _west, compile_gate, label
)
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Slot(NamedTuple):
    front: int
    rear: int
    data: str
    reports: str


def _ops(*indices):
    return tuple(q for i in indices for q in tables()[0][i])


LAUNCH = Card("stop", True, 2).commands()[:153]+_ops(7, 15, 1)
WAIT = _ops(2)*54
DELIVER = _ops(2)*49+_ops(3, 2, 2, 10, 17)
HIDDEN = (107593, 730185, 975945, 205897)


def dates(offset, count):
    """Active slots are determined before the three input bits are known."""
    if not isinstance(offset, int) or offset < 0 or not isinstance(count, int) or count < 1:
        raise ValueError("expected a nonnegative offset and at least one receipt")
    seq = [0]
    while len(seq) < count:
        seq.append(offset+9*seq[-1]+8)
    return tuple(seq)


def _lamp(j, k):
    return 17575+2106*j+234*k, -8101-972*j-108*k, 1


def _input(j):
    return 17489+2106*j, -8065-972*j, 4


def _setup(table, u, phase, offset, count, backend, right):
    if not isinstance(u, int) or u not in range(8) or phase not in (0, 1):
        raise ValueError("expected three input bits and a phase bit")
    active = dates(offset, count)
    i, update = compile_gate(table, (phase, 2+phase))
    head = START + ENDINGS[i] + commands(2, update)
    stream = (LAUNCH if j in active else DELIVER if j+1 in active else WAIT
              for j in range(active[-1]+1))
    seq = head + tuple(q for slot in stream for q in slot) + WAIT[:3]
    west = _west(seq, backend)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    row = Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)
    return row, seq, active, label(i, u)


def replay(table, u, phase=0, offset=1, count=2, backend="auto", right="0", *, writes=None):
    """Read every inter-slot pin, both lamp streams, phases and packets.

    A diagnostic write is keyed by the source slot and changes only the
    final data lamp after sampling. Without writes all samples are raw.
    """
    row, seq, active, initial = _setup(table, u, phase, offset, count, backend, right)
    writes = {} if writes is None else dict(writes)
    if any(j not in active[:-1] or v not in (0, 1) for j, v in writes.items()):
        raise ValueError("writes require a source with a following receipt")
    bit = (table >> u) & 1
    flips = []
    for j, v in sorted(writes.items()):
        if bit != v:
            flips.append(_lamp(j, 8)[:2])
        bit = v

    n = active[-1]+1
    inputs = [(0, j, 1) for j in (15, 54, 92)]
    gate = (15929, -7345, 4)
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [_input(i) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*j, x-18*j, 1) for t, x, _ in heads[:-1] for j in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+[gate]+turns+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flips=flips)
    raw = dict(zip(points, bits))
    if "".join(raw[p] for p in inputs) != f"{u:03b}" or int(raw[gate][::3], 2) != initial:
        raise AssertionError(("ternary input", u))
    for i, point in enumerate(turns):
        if int(raw[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, raw[point], seq[i]))
    for point in pins:
        if raw[point] != "0":
            raise AssertionError(("interior pin", point))

    history = []
    bit = (table >> u) & 1
    q = phase
    for i in range(n+1):
        front, rear = map(int, raw[heads[i]][::3])
        expected = (ENTRY if i in active else HIDDEN)[2*bit+q]
        if int(raw[packets[i]][::-1], 2) != expected:
            raise AssertionError(("packet", i, expected))
        if (front, rear) != (bit if i in active else 0, q):
            raise AssertionError(("pins", i, front, rear))
        if i == n:
            break
        data = "".join(raw[x] for x in lamps[9*i:9*i+9])
        alarm = "".join(raw[x] for x in reports[9*i:9*i+9])
        if data != "0"*8+str(front) or alarm != str(front & (1-rear))+"0"*8:
            raise AssertionError(("nine-way card", i, data, alarm))
        # Independently check the affine receive equation from earlier samples.
        due = (table >> u) & 1 if i == 0 else 0
        if i and i >= offset:
            j, k = divmod(i-offset, 9)
            due = writes[j] if k == 8 and j in writes else int(history[j].data[k])
        if front != due:
            raise AssertionError(("affine return", i, front, due))
        history.append(Slot(front, rear, data, alarm))
        if i in active:
            bit = writes.get(i, int(data[8]))
            q ^= bit
    return name, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=lambda x: int(x, 0), default=MUX)
    parser.add_argument("--input", choices=tuple(f"{i:03b}" for i in range(8)))
    parser.add_argument("--phase", type=int, choices=(0, 1), default=0)
    parser.add_argument("--offset", type=int, default=1)
    parser.add_argument("--count", type=int, default=2, help="receipt count, slot dates grow exponentially")
    parser.add_argument("--write", type=int, nargs=2, metavar=("SLOT", "BIT"), action="append")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    for u in range(8) if args.input is None else [int(args.input, 2)]:
        name, history = replay(args.table, u, args.phase, args.offset, args.count, args.backend, writes=args.write)
        print(name, f"{u:03b}", "front", "".join(str(e.front) for e in history),
              "phase", "".join(str(e.rear) for e in history),
              "reports", [i for i, e in enumerate(history) if e.reports[0] == "1"])
