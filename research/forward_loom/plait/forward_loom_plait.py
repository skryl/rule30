"""Replay the raw Plait controls and compare the physical writes to Bobbin's first sweep."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import blocks, literal, tree
from research.forward_loom.spindle_circuit.forward_loom_spindle_circuit import (ANCHOR, PERIOD, Row, SPATIAL, START,
                                          operation, pack_turn, packet, sample, step)
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SENSOR, VERTICAL

KEYS = {
    "rise": (1, 3, 20, 1, 11, 0),
    "blank": (0, 0, 25, 0, 0, 25),
    "write": (0, 0, 0, 0, 4, 4),
    "judge": (4, 1, 11, 2, 13, 0),
    "reset": (0, 1, 6, 0, 3, 2),
    "pad": (1, 6, 1, 6, 6, 26),
    "release": (0, 0, 0, 0, 3, 0),
    "probe": (5, 0, 0, 2, 0, 1),
}
T = 6*PERIOD


def parse(w):
    """Keep all input digits, with grouping boundaries determined locally."""
    result = []
    k = 0
    while k < len(w):
        if w[k] == "0":
            part = "0"
        elif w.startswith("333033", k):
            part = "333033"
        elif w == "3333":
            part = w
        else:
            raise ValueError("expected a Bobbin depth word")
        result.append(part)
        k += len(part)
    return tuple(result)


def side(w, right):
    digits = "...0.." if w == "0" else w.ljust(6, ".")
    pivot = "judge" if right else "write"
    return tuple("rise" if d == "3" else pivot if d == "0" else
                 "blank" if k < 3 else "pad" for k, d in enumerate(digits))


def program(left, right, n):
    """Only a fixed alternation of separate left and right controls."""
    for k in range(n):
        yield from side(left[k] if k < len(left) else "0", False)
        yield from side(right[k] if k < len(right) else "0", True)
        yield "reset"
    yield "release"
    yield "probe"


@lru_cache(maxsize=None)
def move(phase, key):
    trail = []
    for op in KEYS[key]:
        phase = step(op, phase)
        trail.append(phase)
    return tuple(trail)


@dataclass(frozen=True)
class Record:
    paired: int
    emitted: tuple
    alarm: int | None
    edit: int | None


def trace(left, right, n, edit=None):
    """Simulate the nine register states and inspect the generated cells."""
    if n < 1 or (edit is not None and not 0 <= edit < n):
        raise ValueError("choose a positive scan length and a covered edit")
    keys = iter(program(left, right, n))
    phase = 3
    emitted = []
    for k in range(n):
        start = phase
        states = [phase]
        for j in range(13):
            if j == 6 and k == edit:
                if phase != 3 or k >= len(left) or left[k] != "0":
                    raise ValueError("site 7 can only be raised on a generated zero residue")
                phase = 0
            phase = move(phase, next(keys))[-1]
            states.append(phase)
        if start == 6:
            if set(states) != {6}:
                raise AssertionError("lost veto")
            continue
        for r in (1, 2, 3, 7, 8, 9):
            w = packet(states[r])
            part = (left if r < 6 else right)
            high = k < len(part) and part[k].startswith("3")
            if 2*int(w[4])+int(w[6]) != ((r % 6) if high else 0):
                raise AssertionError(("phase", k, r))
        # Group 3333 at depth zero has no write. A positive right operand
        # following it emits 2 on its first write because its cursor began at 4.
        a = None if k < len(left) and left[k] == "3333" else 3*int(packet(states[6])[7])
        b = None if k < len(right) and right[k] == "3333" else (2 if a is None else 3*int(packet(states[9])[4]))
        if a is not None and b is not None:
            held = int(packet(states[6])[7]) ^ (edit == k)
            if any(int(packet(states[r])[7]) != held for r in range(7, 10)):
                raise AssertionError(("carry", k))
            if (phase == 3) != (3*held == b):
                raise AssertionError(("gate", k))
        emitted.append((a, b))
    phase = move(phase, next(keys))[-1]
    alarm = (13*n+1)*T+ANCHOR if packet(phase)[4:8] == "0110" else None
    if phase not in (0, 4) or move(phase, next(keys))[-1] != phase:
        raise AssertionError("unlatched result")
    return Record(n, tuple(emitted), alarm, None if edit is None else (13*edit+6)*T)


def reference(i, j, edit=None):
    """Use left length only. Check the register against the raw binary Bobbin sweep."""
    a, b = tree(2*i), tree(2*j)
    left, right = parse(a), parse(b)
    ref = trace(left, right, len(left), edit)
    _, _, state = next(row for row in literal(blocks(a+b), 1) if row[0])
    offset = a.count("0")
    for k, (u, v) in enumerate(ref.emitted):
        if u is not None and state.ones[k] != u:
            raise AssertionError(("left child", k))
        if v is not None and state.ones[offset+k] != v:
            raise AssertionError(("right child", k))
    if edit is None and (ref.alarm is not None) != (i == j):
        raise AssertionError("depth law")
    return ref


@lru_cache(maxsize=1)
def panel(keys, backend):
    y = pack_turn(*operation(0), "", backend)
    for key in reversed(keys):
        for op in reversed(KEYS[key]):
            y = pack_turn(*operation(op), y, backend)
    return y


def replay(left, right, n, edit=None, *, backend="auto"):
    """Raw Rule 30 replay for a finite alternating prefix, then a release and one probe."""
    ref = trace(left, right, n, edit)
    keys = tuple(program(left, right, n))
    y = panel(keys, backend)
    row = Row(y+packet(3), -len(y))
    phases = [3]
    for k, key in enumerate(keys):
        i = 0 if k*T == ref.edit else phases[-1]
        phases.extend(move(i, key))
    visits = [(k*PERIOD, packet(i)) for k, i in enumerate(phases)]
    places = [(t+ANCHOR, START, len(SPATIAL)) for t, _ in visits[:-1]]
    date = (13*n+1)*T+ANCHOR
    points = sorted(places+[(t, 0, len(w)) for t, w in visits]
                    +[(date+k, SENSOR, 1) for k in range(len(VERTICAL))])
    flips = [] if edit is None else [(ref.edit, 7)]
    name, words = sample(row, points, backend, flips=flips)
    data = dict(zip(points, words))
    for t, w in visits:
        if data[t, 0, len(w)] != w:
            raise AssertionError(("visit", t))
    spatial = [t for t, j, w in places if data[t, j, w] == SPATIAL]
    expected = [] if ref.alarm is None else [ref.alarm]
    vertical = "".join(data[date+k, SENSOR, 1] for k in range(len(VERTICAL)))
    if spatial != expected or (vertical == VERTICAL) != bool(expected):
        raise AssertionError("alarm")
    return name, visits[-1][0], spatial


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", type=int)
    parser.add_argument("right", type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--one", action="store_true", help="raw replay of the first pair only")
    args = parser.parse_args()
    try:
        z = reference(args.left, args.right, args.edit)
        print("pairs", z.paired, "writes", z.emitted[:12], "alarm", z.alarm, "edit", z.edit)
        if args.raw or args.one:
            n = 1 if args.one else z.paired
            if n != z.paired:
                print("partial check with a release after the first pair")
            print(replay(parse(tree(2*args.left)), parse(tree(2*args.right)), n, args.edit))
    except ValueError as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
