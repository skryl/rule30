"""Replay two possible phase-dependent affine routes on a shared Rule 30 background."""

from argparse import ArgumentParser
from ast import literal_eval

from research.drum.pitch_logic.drum_pitch_logic import ENTRY
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import PAIR, ROOT, STOCK
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import DELIVER, HIDDEN, WAIT, Slot, _ops
from research.drum.pitch_logic_intake_relay.drum_pitch_logic_intake_relay import _input, _lamp
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import _west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _read():
    text = (ROOT / "DrumPitchLogicIntakeFork.lean").read_text()
    ops = literal_eval(text.split("def paths : List Ops :=")[1].split("def serve")[0].strip())
    if len(ops) != 5 or {len(v) for v in ops} != {54}:
        raise ValueError("expected five ordinary slot paths")
    return tuple(_ops(*v) for v in ops)


SERVE = _read()
PAIR_STATES = ((2, 3), (1, 2), (3, 1), (0, 3), (2, 0))


def digit(q):
    return 5 if q else 8


def dates(offset, depth):
    """Return both candidate lists, indexed by the initial phase."""
    if not isinstance(offset, int) or offset < 0 or not isinstance(depth, int) or depth < 1:
        raise ValueError("expected a nonnegative offset and a positive depth")
    result = []
    for a in range(2):
        seq = [0]
        for n in range(depth):
            seq.append(offset+9*seq[-1]+digit(a ^ (n & 1)))
        result.append(tuple(seq))
    return tuple(result)


def _control(offset, depth):
    paths = dates(offset, depth)
    outlets = {(j, digit(w ^ (n & 1))): w
               for w, path in enumerate(paths) for n, j in enumerate(path)}
    slots = sorted(set(paths[0]) | set(paths[1]))
    return {j: (1+(i-1) % 4 if i else 0) for i, j in enumerate(slots)}, outlets


def install(a, offset=1, depth=1, backend="auto", right="0"):
    """Only the physical cell +15 changes with the initial phase."""
    if a not in (0, 1):
        raise ValueError("expected one initial phase bit")
    control, _ = _control(offset, depth)
    stream = (SERVE[control[i]] if i in control else DELIVER if i+1 in control else WAIT
              for i in range(max(control)+1))
    seq = PAIR + tuple(q for slot in stream for q in slot) + WAIT[:3]
    west = _west(seq, backend)
    packet = STOCK ^ (a << 22) ^ (1 << 61)
    return Row(west + f"{packet:02540b}"[::-1], -7-len(west), "0", right), seq


def replay(a, offset=1, depth=1, backend="auto", right="0", *, write=None):
    """Read every slot in one light cone. Optionally write (slot, outlet, bit)."""
    control, outlets = _control(offset, depth)
    row, seq = install(a, offset, depth, backend, right)
    n = max(control)+1
    change = None
    after = a
    if write is not None:
        j, k, v = write
        if (j, k) not in outlets or v not in (0, 1) or offset+9*j+k >= n:
            raise ValueError("choose a candidate outlet whose receipt is in range")
        w = outlets[j, k]
        after = w if v else 1-w
        if a != after:
            change = _lamp(j, k)[:2]

    inputs = [(0, 15, 1), (0, 54, 1), (485, -217, 1)]
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [_input(i) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*r, x-18*r, 1) for t, x, _ in heads[:-1] for r in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+turns+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flip=change)
    raw = dict(zip(points, bits))
    if "".join(raw[p] for p in inputs) != f"{a}1{a}":
        raise AssertionError(("admission", a))
    for i, point in enumerate(turns):
        if int(raw[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, raw[point], seq[i]))
    for point in pins:
        if raw[point] != "0":
            raise AssertionError(("interior pin", point))

    mode, history = 0, []
    for i in range(n+1):
        front, rear = map(int, raw[heads[i]][::3])
        live = i in control
        state = PAIR_STATES[mode][a]
        packet = (ENTRY if live else HIDDEN)[state]
        if int(raw[packets[i]][::-1], 2) != packet:
            raise AssertionError(("packet", i, packet))
        if (front, rear) != (state >> 1 if live else 0, state & 1):
            raise AssertionError(("pins", i, front, rear))
        if i == n:
            break
        data = "".join(raw[x] for x in lamps[9*i:9*i+9])
        alarm = "".join(raw[x] for x in reports[9*i:9*i+9])
        expected = [int(front and k == digit(rear)) for k in range(9)]
        if write and i == write[0]:
            a = after
            b, q = divmod(PAIR_STATES[mode][a], 2)
            for k in range(write[1]+1, 9):
                expected[k] = int(b and k == digit(q))
        if data != "".join(map(str, expected)) or alarm != "0"*9:
            raise AssertionError(("choose", i, data, alarm))
        if write is None:
            due = int(i == 0)
            if i >= offset:
                j, k = divmod(i-offset, 9)
                due |= int((history[j].data if j < i else data)[k])
            if front != due:
                raise AssertionError(("affine return", i, front, due))
        history.append(Slot(front, rear, data, alarm))
        if live:
            mode = 1+mode % 4
    if write:
        j, k, v = write
        if history[offset+9*j+k].front != v:
            raise AssertionError(("written return", j, k, v))
    return name, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--phase", type=int, choices=(0, 1))
    parser.add_argument("--offset", type=int, default=1)
    parser.add_argument("--depth", type=int, default=1, help="number of returns on each path")
    parser.add_argument("--write", type=int, nargs=3, metavar=("SLOT", "OUTLET", "BIT"))
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    for a in range(2) if args.phase is None else [args.phase]:
        name, history = replay(a, args.offset, args.depth, args.backend, write=args.write)
        print(name, a, "high inputs", [i for i, s in enumerate(history) if s.front],
              "high data", [(i, s.data.index("1")) for i, s in enumerate(history) if "1" in s.data])
