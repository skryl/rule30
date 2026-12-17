"""Three-pin Rule 30 gates for simultaneous-test two-counter programs."""

import argparse

from research.double.live_grid import double_live_grid as grid
from research.double.live_mirror import double_live_mirror as mirror
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def length(count):
    return 4*(grid.span(count)+1)


def seed(permit, left, right, *, prefix=False):
    """Exact finite encoding, or just the cone for all phase-55 samples."""
    if not (len(permit) == len(left) == len(right)):
        raise ValueError("mismatched pin lengths")
    size = 2 + (64 if prefix else 256)*len(permit)
    timeline = (1 << size)-1
    for bits, low, phase in ((permit, "0", 45), (left, "1", 49), (right, "1", 51)):
        for n, bit in enumerate(binary(bits)):
            if bit == low:
                timeline ^= 1 << (64*n+phase)
    u, v = timeline, timeline ^ (timeline >> 1)
    data = []
    for _ in range(size):
        data.append("1" if u & 1 else "0")
        u, v = v, (v >> 1) ^ (u | v)
    return Row("".join(reversed(data)), 1-size, left="10")


def _program_words(tables):
    """Each candidate word is fixed by its table and its own two test values."""
    if len(tables) != 4 or len({len(p) for p in tables}) != 1:
        raise ValueError("expected four tables of the same size")
    count = len(tables[0])
    candidates = []
    for d, p in enumerate(tables):
        control = grid.table(p, 0)
        mask = grid.rails(count, 0, d % 2, d // 2)
        candidates.append("".join(min(a, b) for a, b in zip(control, mask)))
    interleaved = "".join(map("".join, zip(*candidates)))
    size = length(count)-4
    return ["1000"+interleaved[q*size:(q+1)*size] for q in range(count)]


def _pin(count, horizon, q, word_at, clock):
    side, layer, _ = grid.geometry(count, horizon)
    if not 0 <= q < count:
        raise ValueError("invalid initial label")
    centre = count*(side*horizon+horizon)+q
    cells = [2*word_at(i, j, r) for i in range(side)
             for j in range(side) for r in range(count)]
    out = []
    for t in range(horizon+1):
        out.extend(reversed(cells) if t % 2 else cells)
        out.append(clock(t, side, layer))
    return "".join(out)[2*centre*length(count):]


def program(tables, horizon, q):
    words = _program_words(tables)
    count = len(words)

    def clock(t, side, layer):
        offsets = (side*count, count, -side*count, 0, -count, 0)
        marks = [4*layer-1+(a if t % 2 else -a) for a in offsets]
        flags = "0"+str(t % 2)+str(int(t == horizon))
        return "".join(flags+"".join(str(int(j == w)) for w in marks)
                       +str(int(j == marks[3]))*(length(count)-9)
                       for j in range(2*layer, 6*layer))

    return _pin(count, horizon, q, lambda i, j, r: words[r], clock)


def operand(count, horizon, q, n, second):
    """Independent threshold bits, one operand per train."""
    if n < 0:
        raise ValueError("negative register")
    mask = (("1100", "0011") if second else ("1010", "0101"))

    def word(i, j, r):
        high = n+(j if second else i) > horizon
        return "1111"+mask[high]*grid.span(count)

    def clock(t, side, layer):
        return "1"*(4*layer*length(count))

    return _pin(count, horizon, q, word, clock)


def trains(tables, horizon, state):
    q, x, y = state
    count = len(tables[0])
    return (program(tables, horizon, q),
            operand(count, horizon, q, x, False),
            operand(count, horizon, q, y, True))


def install(tables, horizon, state):
    return seed(*trains(tables, horizon, state))


def _read(count, lane):
    if lane[0]:
        fields = [lane[j:j+4] for j in range(4, len(lane), 4)]
        if any(sum(f) > 1 for f in fields):
            raise AssertionError("simultaneous active lanes")
        pulses = list(map(any, fields))
    else:
        pulses = [False]*grid.span(count)
    return mirror.read(count, lane[:1]+lane[3:9], lane[1:3], pulses)


def route(count, samples):
    """All inputs to the observer are phase-55 values at site 1."""
    def blocks():
        it = iter(samples)
        while True:
            lane = []
            for _ in range(length(count)):
                try:
                    lane.append(next(it))
                except StopIteration:
                    return
            yield _read(count, lane)
    visits = mirror.route(count, blocks())
    return [(tick//grid.span(count)*length(count), packet) for tick, packet in visits]


def observe(count, row, limit, backend="auto", *, flip=None):
    windows = ((64*n+55, 1, 1) for n in range(limit))
    _, values = sample(row, windows, backend, flip=flip)
    try:
        return route(count, (v == "1" for v in values))
    except StopIteration:
        raise ValueError("incomplete physical trace") from None


def replay(tables, horizon, initial, *, backend="auto"):
    count = len(tables[0])
    pins = trains(tables, horizon, initial)
    row = seed(*pins, prefix=True)
    visits = observe(count, row, len(pins[0]), backend)
    if len(visits) != horizon+1:
        raise AssertionError("incorrect terminal marker")
    state = initial
    for tick, packet in visits:
        q, x, y = state
        table = tables[int(x > 0)+2*int(y > 0)]
        halt = table[q].kind == "halt"
        if packet[:4] != (q, x > 0, y > 0, halt):
            raise AssertionError(("state", tick, state, packet))
        state = state.step(table)
        if not halt and packet.edge()[1] != state.pc:
            raise AssertionError(("edge", tick, state, packet))
    return visits


def example():
    return tuple((grid.Instruction(op),) for op in ("incX", "incY", "incX", "halt"))


def switch(pin=None, backend="auto"):
    """Sample the actual edited prefix, then use the proved unchanged suffix.

    This avoids simulating the entire six-million-tick cone. The Lean
    steering proof covers all physical cells, including the suffix.
    """
    tables = tuple((grid.Instruction("decX", 2) if d == 3 else grid.Instruction("incX"),
                    grid.Instruction("halt"), grid.Instruction("decY", 1, 1))
                   for d in range(4))
    pins = trains(tables, 2, grid.State(0, 1, 1))
    trace = [p == x == y == "1" for p, x, y in zip(*pins)]
    end = 52
    row = seed(*(v[:end] for v in pins), prefix=True)
    windows = [(64*i+55, 1, 1) for i in range(end)]
    phases = {"permit": 46, "left": 50, "right": 52}
    change = (64*51+phases[pin], 1) if pin is not None else None
    _, raw = sample(row, windows, backend, flip=change)
    physical = [v == "1" for v in raw]
    if physical[:-1] != trace[:end-1] or not trace[end-1] or physical[-1] != (pin is None):
        raise AssertionError("unexpected intervention")
    trace[:end] = physical
    return route(3, trace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--steps", type=int, default=1)
    args = parser.parse_args()
    for tick, packet in replay(example(), args.steps, grid.State(0, args.x, args.y)):
        print(tick, packet)
