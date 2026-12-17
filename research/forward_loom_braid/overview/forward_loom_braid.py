"""Keep a raw register through a stream, then use it in any sequence of gates."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


WORDS = (210, 211, 134, 135, 18, 19, 6, 7, 402, 403, 454, 455, 274, 275, 262, 263)
GATES = (689318, 68517, 108695, 1683676, 377807, 662017, 124859, 331029,
         329967, 96481, 291844, 50241, 66821, 301971, 1188094, 691422)


def channel(data):
    return "0"+"".join(b+"0"+b+"0" for b in data)


def compile_program(data, code):
    """The last data bit feeds the first gate. Each gate installs the next pin."""
    if not data:
        raise ValueError("supply at least one bit")
    pins = channel(binary(data))[:-3]
    ops = [(8, 14, 1180+(int(u)^int(v))) for u, v in zip(pins, pins[1:])]
    for f, v in code:
        if f not in range(16) or v not in (0, 1):
            raise ValueError("expected a truth table from 0 to 15 and a next bit")
        ops.append((12, 22, GATES[f] ^ v))
    return ops


def board(a, data, code, *, right="0", backend="auto"):
    if a not in (0, 1):
        raise ValueError("supply one register bit")
    high = width = ticks = 0
    for dt, size, q in compile_program(data, code):
        high = _evolve((high << size) | q, dt)
        width += size
        ticks += dt
    west = preload(word(high, width), ticks, (0,), backend)
    return Row(west+word(6+128*a, 9), -width, right=right)


@dataclass(frozen=True)
class Frame:
    t: int
    j: int
    latch: int
    old: int
    mid: int
    pin: int


def replay(a, data, code=(), *, flip=False, right="0", backend="auto"):
    """Optional diagnostic inverts only the first gate's input pin."""
    code = tuple(code)
    ops = compile_program(data, code)
    if flip and not code:
        raise ValueError("cannot flip the first gate input without a gate")
    row = board(a, data, code, right=right, backend=backend)
    windows = []
    t = j = 0
    for dt, size, q in ops:
        windows.extend(((t, j, 9), (t, j-size, size)))
        t += dt
        j += dt-size
    windows.append((t, j, 9))
    cut = len(ops)-len(code)
    edit = windows[2*cut][:2] if flip else None
    name, samples = sample(row, windows, backend=backend, flip=edit)
    frames = []
    expected = (0, 1-a, 1, 0)
    for k, cells in enumerate(samples[::2]):
        t, j, _ = windows[2*k]
        d, g, h, b = (int(cells[8]), 1-int(cells[7]), int(cells[2]), int(cells[0]))
        if (d, g, h, b) != expected or int(cells[::-1], 2) != WORDS[8*d+4*g+2*h+b]:
            raise AssertionError(("packet", k, cells, expected))
        if k <= cut and k % 4 == 1 and (d, b) != (a, int(data[k//4])):
            raise AssertionError(("protected channel", k))
        frames.append(Frame(t, j, d, g, h, b))
        if k == len(ops):
            break
        _, size, q = ops[k]
        if samples[2*k+1] != word(q, size):
            raise AssertionError(("command", k))
        if k < cut:
            expected = d ^ ((1-g) & h), h, b, b ^ (q & 1)
        else:
            f, v = code[k-cut]
            b ^= int(flip and k == cut)
            expected = f >> (2*d+b) & 1, 1, 0, v
    return name, frames


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="011011001")
    parser.add_argument("--old", type=int, choices=(0, 1), default=1)
    parser.add_argument("--code", default="7:1,6:0,14:0", help="opcode:next_pin pairs")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    code = [tuple(map(int, x.split(":"))) for x in args.code.split(",") if x]
    name, frames = replay(args.old, args.data, code, flip=args.flip)
    print(f"{name}, {frames[-1].t} ticks")
    print(" tick  site   D   G H B   event")
    first = len(frames)-len(code)-1
    for k, frame in enumerate(frames):
        if k == 0:
            event = "load from site 7"
        elif k > first:
            event = "gate "+str(code[k-first-1][0])
        elif k % 4 == 1:
            event = "read"
        else:
            continue
        if k == first and args.flip:
            event += " then flip B"
        print(f"{frame.t:5} {frame.j:5}   {frame.latch}   {frame.old} "
              f"{frame.mid} {frame.pin}   {event}")


if __name__ == "__main__":
    main()
