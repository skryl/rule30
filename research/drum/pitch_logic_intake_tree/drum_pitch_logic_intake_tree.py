"""Replicate a computed ternary gate down all three affine return branches."""

from argparse import ArgumentParser

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, commands
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import STOCK
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import DELIVER, HIDDEN, WAIT, Slot, _input, _lamp, _ops
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import (
    ENDINGS, MUX, START, WIDTH, _west, compile_gate, label
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

OUTLETS = (2, 5, 8)
OPENING = _ops(0, 1) + _ops(2)*10 + _ops(3, 11)
REPEAT = _ops(4, 7, 1) + _ops(2)*11 + _ops(3, 4, 11, 11)
LAUNCH = OPENING + REPEAT*2 + _ops(4, 7, 15, 1)


def generations(offset, depth):
    """The command schedule depends on the offset and depth alone."""
    if not isinstance(offset, int) or offset < 0 or not isinstance(depth, int) or depth < 0:
        raise ValueError("expected a nonnegative offset and depth")
    layers = [(0,)]
    for _ in range(depth):
        layers.append(tuple(offset+9*j+k for j in layers[-1] for k in OUTLETS))
    return tuple(layers)


def install(table, u, phase=0, offset=1, depth=1, backend="auto", right="0"):
    if not isinstance(u, int) or u not in range(8) or phase not in (0, 1):
        raise ValueError("expected three input bits and a phase bit")
    active = frozenset(j for layer in generations(offset, depth) for j in layer)
    i, update = compile_gate(table, (phase, 2+phase))
    head = START + ENDINGS[i] + commands(2, update)
    stream = (LAUNCH if j in active else DELIVER if j+1 in active else WAIT
              for j in range(max(active)+1))
    seq = head + tuple(q for slot in stream for q in slot) + WAIT[:3]
    west = _west(seq, backend)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    row = Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)
    return row, seq, active, label(i, u)


def replay(table, u, phase=0, offset=1, depth=1, backend="auto", right="0", *, write=None):
    """Verify every packet and lamp in the ordinary orbit or a single-site control test.

    Optional write=(source slot, outlet, bit) is applied after reading
    that lamp. It affects all later uses of the shared signal.
    """
    row, seq, active, initial = install(table, u, phase, offset, depth, backend, right)
    change = None
    bit = (table >> u) & 1
    if write is not None:
        j, k, v = write
        if j not in active or k not in OUTLETS or v not in (0, 1) or offset+9*j+k not in active:
            raise ValueError("choose a live source outlet with a receipt in range")
        if bit != v:
            change = _lamp(j, k)[:2]

    n = max(active)+1
    inputs = [(0, j, 1) for j in (15, 54, 92)]
    gate = (15929, -7345, 4)
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [_input(i) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*j, x-18*j, 1) for t, x, _ in heads[:-1] for j in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+[gate]+turns+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flip=change)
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
        expected = ["0"]*9
        if i in active:
            for k in OUTLETS:
                expected[k] = str(bit)
                if write and (i, k) == tuple(write[:2]):
                    bit = write[2]
            q ^= bit
        if data != "".join(expected) or alarm != "0"*9:
            raise AssertionError(("triple card", i, data, alarm))
        if write is None:
            due = (table >> u) & 1 if i == 0 else 0
            if i >= offset:
                j, k = divmod(i-offset, 9)
                due |= int((history[j].data if j < i else data)[k])
            if front != due:
                raise AssertionError(("affine return", i, front, due))
        history.append(Slot(front, rear, data, alarm))
    if write is not None:
        j, k, v = write
        target = history[offset+9*j+k]
        if target.front != v or target.data[2::3] != str(v)*3:
            raise AssertionError(("written return", j, k, v))
    return name, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=lambda x: int(x, 0), default=MUX)
    parser.add_argument("--input", choices=tuple(f"{i:03b}" for i in range(8)))
    parser.add_argument("--phase", type=int, choices=(0, 1), default=0)
    parser.add_argument("--offset", type=int, default=1)
    parser.add_argument("--depth", type=int, default=1, help="number of complete return generations")
    parser.add_argument("--write", type=int, nargs=3, metavar=("SLOT", "OUTLET", "BIT"))
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    for u in range(8) if args.input is None else [int(args.input, 2)]:
        name, history = replay(args.table, u, args.phase, args.offset, args.depth, args.backend,
                               write=args.write)
        print(name, f"{u:03b}", "high inputs", [i for i, s in enumerate(history) if s.front],
              "live phases", [history[i].rear for layer in generations(args.offset, args.depth)
                              for i in layer])
