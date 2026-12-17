"""Three interleaved affine returns carrying two independent bits and their parity."""

from argparse import ArgumentParser

from research.drum.pitch_logic.drum_pitch_logic import ENTRY
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import PAIR, STOCK
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import HIDDEN, LAUNCH, WAIT, Slot, _ops
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import _west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DELIVER = _ops(2)*46+_ops(10, 8, 2, 3, 2, 2, 10, 17)


def dates(offset, count):
    if not isinstance(offset, int) or offset < 0 or not isinstance(count, int) or count < 1:
        raise ValueError("expected a nonnegative offset and at least one receipt")
    active = [0, 2, 4][:count]
    while len(active) < count:
        active.append(offset+9*active[-3]+8)
    return tuple(active)


def _lamp(j, k):
    return 4783+2106*j+234*k, -2197-972*j-108*k, 1


def _input(j):
    return 4697+2106*j, -2161-972*j, 4


def install(u, offset=1, count=4, backend="auto", right="0"):
    """Install the same schedule for all four assignments, changing only +15 and +54."""
    if not isinstance(u, int) or u not in range(4):
        raise ValueError("expected a two-bit input")
    active = dates(offset, count)
    stream = (LAUNCH if j in active else DELIVER if j+1 in active else WAIT
              for j in range(active[-1]+1))
    seq = PAIR + tuple(q for slot in stream for q in slot) + WAIT[:3]
    west = _west(seq, backend)
    a, c = divmod(u, 2)
    packet = STOCK ^ (a << 22) ^ (c << 61)
    row = Row(west + f"{packet:02540b}"[::-1], -7-len(west), "0", right)
    return row, seq, active


def _edits(u, active, writes):
    if any(j not in active[:-1] or v not in (0, 1) for j, v in writes.items()):
        raise ValueError("writes require an active source with a following receipt")
    q, b = divmod(u, 2)
    flips = []
    for j in active:
        v = writes.get(j, b)
        if v != b:
            flips.append(_lamp(j, 8)[:2])
        b, q = q, q ^ v
    return flips


def replay(u, offset=1, count=4, backend="auto", right="0", *, writes=None):
    """Check every raw register packet, command, front, phase and sampled lamp.

    Optional edits of the last data lamp are applied after sampling the
    source. The parity chain then uses the edited value.
    """
    row, seq, active = install(u, offset, count, backend, right)
    writes = {} if writes is None else dict(writes)
    flips = _edits(u, active, writes)
    n = active[-1]+1
    inputs = [(0, 15, 1), (0, 54, 1), (485, -217, 1)]
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [_input(i) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*j, x-18*j, 1) for t, x, _ in heads[:-1] for j in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+turns+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flips=flips)
    raw = dict(zip(points, bits))
    a, c = divmod(u, 2)
    if "".join(raw[p] for p in inputs) != f"{a}{c}{a}":
        raise AssertionError(("admission", u))
    for i, point in enumerate(turns):
        if int(raw[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, raw[point], seq[i]))
    for point in pins:
        if raw[point] != "0":
            raise AssertionError(("interior pin", point))

    history = []
    b, q = c, a
    for i in range(n+1):
        front, rear = map(int, raw[heads[i]][::3])
        expected = ENTRY[2*b+q] if i in active else HIDDEN[2*(b ^ q)+q]
        if int(raw[packets[i]][::-1], 2) != expected:
            raise AssertionError(("packet", i, expected))
        if (front, rear) != (b if i in active else 0, q):
            raise AssertionError(("pins", i, front, rear))
        if i == n:
            break
        data = "".join(raw[x] for x in lamps[9*i:9*i+9])
        alarm = "".join(raw[x] for x in reports[9*i:9*i+9])
        if data != "0"*8+str(front) or alarm != str(front & (1-rear))+"0"*8:
            raise AssertionError(("nine-way card", i, data, alarm))
        if not writes:
            due = {0: c, 2: a, 4: a ^ c}.get(i, 0)
            if i >= offset:
                j, k = divmod(i-offset, 9)
                due |= int((history[j].data if j < i else data)[k])
            if front != due:
                raise AssertionError(("affine return", i, front, due))
        history.append(Slot(front, rear, data, alarm))
        if i in active:
            b, q = q, q ^ writes.get(i, int(data[8]))
    return name, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", choices=("00", "01", "10", "11"))
    parser.add_argument("--offset", type=int, default=1)
    parser.add_argument("--count", type=int, default=4, help="total visits across the three chains")
    parser.add_argument("--write", type=int, nargs=2, metavar=("SLOT", "BIT"), action="append")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    for u in range(4) if args.input is None else [int(args.input, 2)]:
        name, history = replay(u, args.offset, args.count, args.backend, writes=args.write)
        print(name, f"{u:02b}", "active", [(i, history[i].front, history[i].rear)
              for i in dates(args.offset, args.count)],
              "reports", [i for i, s in enumerate(history) if s.reports[0] == "1"])
