"""Simultaneous affine replication of two input bits and their parity."""

from argparse import ArgumentParser

from research.drum.pitch_logic.drum_pitch_logic import ENTRY
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import PAIR, STOCK
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import DELIVER, HIDDEN, WAIT, Slot
from research.drum.pitch_logic_intake_relay.drum_pitch_logic_intake_relay import DELIVER as ROTATE
from research.drum.pitch_logic_intake_relay.drum_pitch_logic_intake_relay import _input, _lamp
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import _west
from research.drum.pitch_logic_intake_tree.drum_pitch_logic_intake_tree import LAUNCH, OUTLETS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def generations(offset, depth):
    if not isinstance(offset, int) or offset < 4 or not isinstance(depth, int) or depth < 0:
        raise ValueError("expected offset >= 4 and nonnegative depth")
    layers = [(0, 2, 4)]
    for _ in range(depth):
        layers.append(tuple(offset+9*j+k for j in layers[-1] for k in OUTLETS))
    return tuple(layers)


def _calendar(offset, depth):
    roots, turns, releases = {}, set(), {}
    rotate = False
    for level, layer in enumerate(generations(offset, depth)):
        width = 3**level
        for i, j in enumerate(layer):
            roots[j] = i//width
            if j:
                releases[j-1] = ROTATE if rotate else DELIVER
            rotate = (i+1) % width == 0
            if rotate:
                turns.add(j)
    return roots, turns, releases


def install(u, offset=4, depth=1, backend="auto", right="0"):
    """The western control depends only on the date parameters."""
    if not isinstance(u, int) or u not in range(4):
        raise ValueError("expected a two-bit input")
    roots, _, release = _calendar(offset, depth)
    stream = (LAUNCH if j in roots else release.get(j, WAIT) for j in range(max(roots)+1))
    seq = PAIR + tuple(q for slot in stream for q in slot) + WAIT[:3]
    west = _west(seq, backend)
    a, c = divmod(u, 2)
    packet = STOCK ^ (a << 22) ^ (c << 61)
    row = Row(west + f"{packet:02540b}"[::-1], -7-len(west), "0", right)
    return row, seq


def replay(u, offset=4, depth=1, backend="auto", right="0", *, write=None):
    """Test ordinary delivery or one write=(source slot, outlet, value)."""
    row, seq = install(u, offset, depth, backend, right)
    roots, turns, _ = _calendar(offset, depth)
    a, c = divmod(u, 2)
    values = (c, a, a ^ c)
    n = max(roots)+1
    change = None
    if write is not None:
        j, k, v = write
        if j not in roots or k not in OUTLETS or v not in (0, 1) or offset+9*j+k not in roots:
            raise ValueError("choose a live source outlet with a receipt in range")
        if values[roots[j]] != v:
            change = _lamp(j, k)[:2]

    inputs = [(0, 15, 1), (0, 54, 1), (485, -217, 1)]
    commands = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [_input(i) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*j, x-18*j, 1) for t, x, _ in heads[:-1] for j in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+commands+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flip=change)
    raw = dict(zip(points, bits))
    if "".join(raw[p] for p in inputs) != f"{a}{c}{a}":
        raise AssertionError(("admission", u))
    for i, point in enumerate(commands):
        if int(raw[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, raw[point], seq[i]))
    for point in pins:
        if raw[point] != "0":
            raise AssertionError(("interior pin", point))

    history = []
    b, q, rotate = c, a, False
    for i in range(n+1):
        front, rear = map(int, raw[heads[i]][::3])
        live = i in roots
        hidden = b ^ q if rotate else b
        packet = ENTRY[2*b+q] if live else HIDDEN[2*hidden+q]
        if int(raw[packets[i]][::-1], 2) != packet:
            raise AssertionError(("packet", i, packet))
        if (front, rear) != (b if live else 0, q):
            raise AssertionError(("pins", i, front, rear))
        if i == n:
            break
        data = "".join(raw[x] for x in lamps[9*i:9*i+9])
        alarm = "".join(raw[x] for x in reports[9*i:9*i+9])
        expected = ["0"]*9
        if live:
            for k in OUTLETS:
                expected[k] = str(b)
                if write and (i, k) == tuple(write[:2]):
                    b = write[2]
            rotate = i in turns
            b, q = q if rotate else b, q ^ b
        if data != "".join(expected) or alarm != "0"*9:
            raise AssertionError(("triple card", i, data, alarm))
        if write is None:
            due = {0: c, 2: a, 4: a ^ c}.get(i, 0)
            if i >= offset:
                j, k = divmod(i-offset, 9)
                due |= int(history[j].data[k])
            if front != due or (live and front != values[roots[i]]):
                raise AssertionError(("affine return", i, front, due))
        history.append(Slot(front, rear, data, alarm))
    if write is not None:
        j, k, v = write
        target = history[offset+9*j+k]
        phase = history[j].rear ^ (v if k == 5 else 0)
        if (target.front, target.rear, target.data[2::3]) != (v, phase, str(v)*3):
            raise AssertionError(("written return", j, k, v))
    return name, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", choices=("00", "01", "10", "11"))
    parser.add_argument("--offset", type=int, default=4)
    parser.add_argument("--depth", type=int, default=1, help="complete generations after the roots")
    parser.add_argument("--write", type=int, nargs=3, metavar=("SLOT", "OUTLET", "BIT"))
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    for u in range(4) if args.input is None else [int(args.input, 2)]:
        name, history = replay(u, args.offset, args.depth, args.backend, write=args.write)
        print(name, f"{u:02b}", "high inputs", [i for i, s in enumerate(history) if s.front])
        for i, layer in enumerate(generations(args.offset, args.depth)):
            print("depth", i, "front", "".join(str(history[j].front) for j in layer),
                  "rear", "".join(str(history[j].rear) for j in layer))
