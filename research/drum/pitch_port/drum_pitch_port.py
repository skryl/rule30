"""Two physical control cells per slot on a repeating phase-zero program."""

from argparse import ArgumentParser
from itertools import product

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch.drum_pitch import COPY, E, INVERT, L, PACKETS, START, U, V, W, WAIT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


DEMO = ("110", "111", "100", "000", "011", "101", "001", "010")
HEAD = ((87460, 349604), (120228, 382372))


def decode(op):
    if not isinstance(op, str) or len(op) != 3 or set(op) - {"0", "1"}:
        raise ValueError("expected three bits for data, mask, and inversion")
    return tuple(map(int, op))


def commands(size, op):
    u, v, w = decode(op)
    close = INVERT if w else COPY
    gate = (HEAD[u][v],) + L[1:]
    return START + WAIT*(4*size-2) + E + gate + U + V + W + close


def install(size, start, program, left="0", right="0"):
    """No simulated state enters preparation of the western tape."""
    if size < 1 or start not in (0, 1) or not program:
        raise ValueError("expected positive size, a starting bit, and a nonempty program")
    tape = strip(tuple(q for op in program for q in commands(size, op)))
    seed = 1250 + 8*start
    return Row(tape + f"{seed:012b}"[::-1], -4-len(tape), left, right)


def update(bit, u, v, w):
    return (u & (bit if v else 1)) ^ w


def replay(size, start, program, backend="auto", left="0", right="0"):
    row = install(size, start, program, left, right)
    width = 20*size
    count = width*len(program)
    boundary = [(39*k, -4-18*k, 12) for k in range(0, count+1, width)]
    gates = [(39*k, -8-18*k, 4) for k in range(width-5, count, width)]
    cells = [(39*k, -4-18*k, 12) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(cells + gates + lamps)
    name, data = sample(row, windows, backend)
    raw = {loc: int(bits[::-1], 2) for loc, bits in zip(windows, data)}
    values = [raw[p] >> 3 & 1 for p in boundary]
    slots = [decode(op) for op in program]
    trials = 0

    def check_later(r, first, flips):
        _, out = sample(row, boundary[r+1:], backend, flips=flips)
        bit = first
        for j, word in enumerate(out, r+1):
            if int(word[::-1], 2) != 1250 + 8*bit:
                raise AssertionError(("post-intervention mismatch", r, j, flips))
            if j < len(slots):
                bit = update(bit, *slots[j])

    if values[0] != start:
        raise AssertionError("incorrect initial pin")
    for r, (u, v, w) in enumerate(slots):
        bit = values[r]
        t, x, _ = gates[r]
        controls = raw[gates[r]]
        if (controls & 1, controls >> 3) != (u, v):
            raise AssertionError(("incorrect control cells", r))
        if raw[boundary[r+1]] != 1250 + 8*update(bit, u, v, w):
            raise AssertionError(("incorrect rearm", r))
        for i in range(width):
            k = width*r+i
            phase = PACKETS.index(raw[cells[k]] >> 4)
            pin = raw[cells[k]] >> 3 & 1
            if pin != (bit if i == 0 else 0):
                raise AssertionError(("pin mismatch", k))
            if i < width-5:
                if raw[lamps[k]] != (not pin and phase == 4):
                    raise AssertionError(("lamp mismatch", k))
                nxt = (0, 1, 4, 3, 2)[phase] if pin else (phase+3) % 5
                if raw[cells[k+1]] >> 4 != PACKETS[nxt]:
                    raise AssertionError(("phase mismatch", k))
                if i % 5 == 4 and raw[lamps[k]] != bit:
                    raise AssertionError(("sample mismatch", k))
        for a, d in product((0, 1), repeat=2):
            if (a, d) == (u, v):
                continue
            flips = ([(t, x)] if a != u else []) + ([(t, x+3)] if d != v else [])
            check_later(r, update(bit, a, d, w), flips)
            trials += 1
        for i in (4, 15*size-1):
            check_later(r, update(bit ^ 1, u, v, w), [lamps[width*r+i][:2]])
            trials += 1
    return name, count, values, trials


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*", default=DEMO)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--start", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("backend, blocks, boundary bits, independent interventions")
    print(replay(args.size, args.start, args.program, args.backend))
