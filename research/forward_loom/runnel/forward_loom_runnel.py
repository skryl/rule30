"""Check the stationary eight-cycle, intermediate Bobbin words and a one-cell veto."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import blocks, literal, tree
from research.forward_loom.plait.forward_loom_plait import (ANCHOR, KEYS, PERIOD, Row, SENSOR, SPATIAL,
                                START, T, VERTICAL, operation, pack_turn, packet,
                                sample, step)

OPS = {
    "3": (8, 3, 1, 1, 3, 1),
    "0": (20, 20, 4, 25, 1, 25),
    "store": (1, 2, 2, 6, 2, 2),
    "judge": (13, 3, 2, 6, 26, 4),
    "idle": KEYS["blank"],
    "release": KEYS["release"],
    "probe": KEYS["probe"],
}
PHASE = (3, 0, 2, 8, 4, 7, 1, 5)


def width(d):
    if d < 0:
        raise ValueError("negative depth")
    return (5**(d+1)-1)//4


def chunks(d, raw):
    """Read the original digits in fixed-width high groups and single zeros."""
    limit = width(d)
    i = 0
    result = []
    while i < len(raw):
        n = limit if raw[i] == "3" else 1
        w = raw[i:i+n]
        if len(w) != n or set(w)-set("03"):
            raise ValueError("incomplete raw group")
        result.append(w)
        i += n
    return result


def panel(d, raw):
    return tuple(raw)+("idle",)*(width(d)-len(raw))


def commands(d, left, right, pairs):
    for k in range(pairs):
        yield from panel(d, left[k] if k < len(left) else "0")
        yield "store"
        yield from panel(d, right[k] if k < len(right) else "0")
        yield "judge"
    yield "release"
    yield "probe"


@lru_cache(maxsize=None)
def move(i, name):
    trace = []
    for op in OPS[name]:
        i = step(op, i)
        trace.append(i)
    return tuple(trace)


def read(phases, pos, site):
    return int(packet(phases[pos])[site])


def reduction(phases, k, r, raw):
    """Recover a generation by testing for changes of site 7."""
    output = []
    for group in chunks(r, raw):
        end = k+len(group)
        output.append(3*(read(phases, k, 7) ^ read(phases, end, 7)))
        k = end
    return tuple(output)


@dataclass(frozen=True)
class Record:
    pairs: int
    writes: tuple
    alarm: int | None
    edit: int | None
    layers: tuple


def trace(d, left, right, n, edit=None):
    if n < 1 or (edit is not None and not 0 <= edit < d):
        raise ValueError("choose positive length and an edit below the public depth")
    pos = None if edit is None else 4*width(edit)+1
    phases = [3]
    for k, name in enumerate(commands(d, left, right, n)):
        i = phases[-1]
        if k == pos:
            if i != 3 or read(phases, 3*width(edit)+1, 7) != 1:
                raise AssertionError("missing internal transition")
            i = 0
        phases.append(move(i, name)[-1])
    w = width(d)
    pairs = []
    layers = [([], []) for _ in range(d+1)]
    for k in range(n):
        begin = k*2*(w+1)
        other = begin+w+1
        if phases[begin] == 6:
            if phases[other+w+1] != 6:
                raise AssertionError("lost veto")
            continue
        a, b = read(phases, other, 6), read(phases, other+w, 7)
        if k or edit is None:
            if a != read(phases, begin+w, 7):
                raise AssertionError("left storage")
        if read(phases, other+w, 6) != (a == b):
            raise AssertionError("comparison")
        if (phases[other+w+1] == 3) != (a == b):
            raise AssertionError("latch")
        pairs.append((3*a, 3*b))
        if edit is None:
            for r, (u, v) in enumerate(layers):
                if k < len(left):
                    u.extend(reduction(phases, begin, r, left[k]))
                if k < len(right):
                    v.extend(reduction(phases, other, r, right[k]))
    if phases[-2] != phases[-1] or phases[-1] not in (0, 4):
        raise AssertionError("probe")
    alarm = (len(phases)-2)*T+ANCHOR if phases[-1] == 4 else None
    return Record(n, tuple(pairs), alarm, None if pos is None else pos*T,
                  tuple((tuple(u), tuple(v)) for u, v in layers))


def reference(d, i, j, edit=None):
    if min(i, j) < 0:
        raise ValueError("negative operand")
    a, b = tree(2*i+d), tree(2*j+d)
    left, right = chunks(d, a), chunks(d, b)
    ref = trace(d, left, right, len(left), edit)
    if edit is not None:
        if i != j:
            raise ValueError("use the diagnostic on equal inputs")
        if ref.alarm is not None:
            raise AssertionError("missed intervention")
        return ref
    if (ref.alarm is not None) != (i == j):
        raise AssertionError("depth law")
    for r, (_, _, state) in enumerate(literal(blocks(a+b), d)):
        u, v = ref.layers[r]
        m = len(tree(2*i+d-r))
        if state.ones[:len(u)] != u or state.ones[m:m+len(v)] != v:
            raise AssertionError(("mismatched source layer", r))
        if i == j and state.ones != u+v:
            raise AssertionError(("incomplete layer", r))
    return ref


@lru_cache(maxsize=1)
def west(keys, backend):
    y = pack_turn(*operation(0), "", backend)
    for key in reversed(keys):
        for op in reversed(OPS[key]):
            y = pack_turn(*operation(op), y, backend)
    return y


def replay(d, left, right, n, edit=None, *, backend="auto"):
    """Check each physical return and the first complete alarm window."""
    ref = trace(d, left, right, n, edit)
    keys = tuple(commands(d, left, right, n))
    y = west(keys, backend)
    row = Row(y+packet(3), -len(y))
    phases = [3]
    for k, key in enumerate(keys):
        phases.extend(move(0 if k*T == ref.edit else phases[-1], key))
    visits = [(k*PERIOD, packet(i)) for k, i in enumerate(phases)]
    places = [(t+ANCHOR, START, len(SPATIAL)) for t, _ in visits[:-1]]
    date = (len(keys)-1)*T+ANCHOR
    points = sorted(places+[(t, 0, len(w)) for t, w in visits]
                    +[(date+k, SENSOR, 1) for k in range(len(VERTICAL))])
    flips = [] if edit is None else [(ref.edit, 7)]
    name, values = sample(row, points, backend, flips=flips)
    data = dict(zip(points, values))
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
    parser.add_argument("d", type=int)
    parser.add_argument("i", type=int)
    parser.add_argument("j", type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--one", action="store_true", help="release after one pair for a raw check")
    a = parser.parse_args()
    try:
        result = reference(a.d, a.i, a.j, a.edit)
        print("pairs", result.pairs, "writes", result.writes[:12], "alarm", result.alarm,
              "edit", result.edit)
        if a.edit is None:
            for r, (u, v) in enumerate(result.layers):
                print("generation", r, "entries", len(u), len(v), "front", u[:12], v[:12])
        if a.raw or a.one:
            left, right = (chunks(a.d, tree(2*i+a.d)) for i in (a.i, a.j))
            if a.one:
                print("partial check with release after one pair")
            print(replay(a.d, left, right, 1 if a.one else len(left), a.edit))
    except ValueError as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
