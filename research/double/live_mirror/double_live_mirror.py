"""Read finite two-counter runs using one Rule 30 column and midpoint markers."""

import argparse
from typing import NamedTuple

from research.double.live_grid import double_live_grid as grid
from research.double.live.double_live import seed
from research.double.live_scale.double_live_scale import _prefix_from_streams
from research.general.orbits.orbits import sample


def _layers(count, horizon, q, words, program):
    """Reflect each second data layer and insert the clock gap."""
    s = grid.span(count)
    side, layer, _ = grid.geometry(count, horizon)
    if not 0 <= q < count:
        raise ValueError("invalid initial label")
    centre = count*(side*horizon+horizon)+q
    cells = [words[s*j:s*(j+1)]*2 for j in range(layer)]
    offsets = (side*count, count, -side*count, 0, -count, 0)
    out = []
    for t in range(horizon+1):
        back = t % 2
        out.extend(reversed(cells) if back else cells)
        if program:
            markers = [4*layer-1+(a if back else -a) for a in offsets]
            for j in range(2*layer, 6*layer):
                pad = str(int(j == markers[3]))*(s-7)
                out.append("0"+"".join(str(int(r == j)) for r in markers)+pad)
        else:
            out.append((str(back)+str(int(t == horizon))+"0"*(s-2))*(4*layer))
    return "".join(out)[2*centre*s:]


def table(program, horizon, q):
    return _layers(len(program), horizon, q, grid.table(program, horizon), True)


def rails(count, horizon, q, x, y):
    return _layers(count, horizon, q, grid.rails(count, horizon, x, y), False)


def install(program, horizon, state, word=0):
    return seed(table(program, horizon, state.pc),
                rails(len(program), horizon, *state), word)


class Block(NamedTuple):
    packet: grid.Packet
    b: tuple
    c: tuple

    def beacon(self, d):
        return not self.b[0] and self.b[1+d]


def read(count, b, c, pulses):
    bits = count.bit_length()
    fields = [sum(int(pulses[j+k]) << k for k in range(bits))
              for j in range(4, grid.span(count), bits)]
    packet = grid.Packet(fields[0], *pulses[:3], tuple(fields[1:]))
    return Block(packet, tuple(b), tuple(c))


def route(count, blocks):
    """One forward pass over packet observations. Only the label count is given.

    Record the current command, count packets to its first beacon, then
    count down the remaining interval. The final flag ends the pass.
    """
    stream = iter(blocks)
    visits = []
    i = 0
    while True:
        current = next(stream).packet
        visits.append((i*64*grid.span(count), current))
        d, dest = current.edge() or (3, current.pc)
        k = 1
        marker = next(stream)
        while not marker.beacon(d):
            marker = next(stream)
            k += 1
        back, final = marker.c
        if final:
            return visits
        correction = dest-current.pc if back else current.pc-dest
        remaining = k+2*correction
        if remaining < 1:
            raise AssertionError(("early return", current, k, back))
        for _ in range(remaining-1):
            next(stream)
        i += k+remaining


def _columns(count, row, limit, backend, flip):
    """Collect a finite cone in one batch. Every requested site is 1."""
    slots = grid.span(count)
    phases = [(64*j+u, 1, 1) for j in range(slots) for u in (58, 60, 61)
              if u == 61 or (u == 58 and j < 7) or (u == 60 and j < 2)]
    windows = ((i*64*slots+t, a, n) for i in range(limit) for t, a, n in phases)
    _, raw = sample(row, windows, backend, flip=flip)
    data = iter(s == "1" for s in raw)
    for _ in range(limit):
        b, c, pulses = [], [], []
        for j in range(slots):
            if j < 7:
                b.append(next(data))
            if j < 2:
                c.append(b[-1] ^ next(data))
            pulses.append(next(data))
        yield read(count, b, c, pulses)


def observe(count, row, limit, backend="auto", *, flip=None):
    """The limit bounds the simulated cone. Only the last marker ends a run."""
    try:
        return route(count, _columns(count, row, limit, backend, flip))
    except StopIteration:
        raise ValueError("incomplete column") from None


def replay(program, horizon, initial, *, word=0, backend="auto"):
    """Independent arithmetic check after running the column observer."""
    count = len(program)
    b = table(program, horizon, initial.pc)
    c = rails(count, horizon, *initial)
    row = _prefix_from_streams(b, c, word, 64*len(b))
    visits = observe(count, row, len(b)//grid.span(count), backend)
    if len(visits) != horizon+1:
        raise AssertionError("terminal flag")
    state = initial
    for tick, packet in visits:
        ready = program[state.pc].kind == "halt"
        if packet[:4] != (state.pc, state.x > 0, state.y > 0, ready):
            raise AssertionError(("state", tick, state, packet))
        state = state.step(program)
        if not ready and packet.edge()[1] != state.pc:
            raise AssertionError(("edge", tick, state, packet))
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--steps", type=int, default=1)
    args = parser.parse_args()
    example = (grid.Instruction("decX", 0, 1), grid.Instruction("halt"))
    for tick, event in replay(example, args.steps, grid.State(0, args.x, 0)):
        print(tick, event)
