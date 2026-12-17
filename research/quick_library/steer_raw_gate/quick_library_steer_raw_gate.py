"""A chain of six-tick Boolean gates from an arbitrary raw contact.

Each gate consumes one data cell and an operand two sites to its west.
The gate opcode selects the truth table bit with address s+2*d.
No cell east of the register participates in the preparation.
"""
from argparse import ArgumentParser

from research.flare.pin.flare_pin import KEY, bit, place
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.quick_library.steer_switch_bell.quick_library_steer_switch_bell import _back
from research.general.rule30.rule30 import Row

TABLE = (0x29, 0x3c, 0x1a, 0x20b, 0xdd, 0x8b, 0xea, 0x83,
         0x82, 0xeb, 0x8a, 0xdc, 0x20a, 0x1b, 0x3d, 0x28)


def gate(op, s, d):
    return op >> (s+2*d) & 1


def past(z, t):
    """Two boundary rays without their endpoint."""
    a = b = 0
    for i in range(t):
        a |= (z & 1) << i
        b |= ((z >> 1) & 1) << i
        z ^= (z >> 1) | (z >> 2)
    return a, b


def layout(ops, t):
    """The desired strip at the contact, independent of the data cell."""
    a = place(t+6*len(ops))
    west = "".join(str(bit(83+i-(a-9))) for i in range(1, a-9))+KEY
    for op, d in reversed(ops):
        if op not in range(16) or d not in (0, 1):
            raise ValueError("expected four-bit opcodes and bit operands")
        word = TABLE[op]
        west = _back(west, 6, *past(word, 6))+bits(word+256*d, 10)
    return west


def mount(source, t, site, ops):
    """Mount source(t, site) and preserve its east-going rays at every tick."""
    if t < 0:
        raise ValueError("negative time")
    west = layout(ops, t)
    q = site-t
    z = sum(source[q+k] << k for k in range(2*t))
    west = _back(west, t, *past(z, t)) if t else west
    # Copy a whole number of periods from the east if the source ends before q.
    end = source.start+len(source.data)
    if q > end:
        end += ((q-end+len(source.right)-1)//len(source.right))*len(source.right)
    suffix = "".join(str(source[i]) for i in range(q, end))
    left = "".join(str(bit(38-i)) for i in range(143))
    return Row(west+suffix, 1, left, source.right)


def replay(source, t, site, ops, *, edits=(), backend="auto", contacts=()):
    """Edits are (index, 's' or 'd') and occur after sampling a frame."""
    row = mount(source, t, site, ops)
    n = len(ops)
    end = t+6*n
    a = place(end)
    j = a+4*n
    due = end+2*a-3
    changes = tuple(edits)
    if any(i not in range(n) or p not in ("s", "d") for i, p in changes):
        raise ValueError("each edit selects an instruction index and one of s,d")
    if len(set(changes)) != len(changes):
        raise ValueError("duplicate edit")
    flips = [(t+6*i, j-4*i-(2 if p == "d" else 0)) for i, p in changes]
    probes = [(u, site-t+u, 2) for u in range(t)]+[(t, site, 1)]
    _, data = sample(source, probes, backend)
    checks = {(u, j-t+u, w): b for (u, _, w), b in zip(probes, data)}
    for u, offset, value in contacts:
        checks[u, j+offset, 1] = str(value)
    s = int(data[-1])
    history = [s]
    for i, (op, d) in enumerate(ops):
        checks[t+6*i, j-4*i-10, 11] = bits(TABLE[op]+256*d+1024*s, 11)
        s = gate(op, s ^ ((i, "s") in changes), d ^ ((i, "d") in changes))
        history.append(s)
    checks[end, a-9, 10] = KEY+str(s)
    windows = sorted([*checks, *((u, 2, 1) for u in range(due+35))])
    runner, values = sample(row, windows, backend, flips=flips)
    clock = []
    for key, word in zip(windows, values):
        if key[1] == 2:
            clock.append(word)
        elif checks[key] != word:
            raise AssertionError((key, word, checks[key]))
    first = next((i for i in range(1, len(clock)) if clock[i-1] == clock[i] == "0"), None)
    miss = next((i for i, b in enumerate(clock) if int(b) != bit(40+39*i)), None)
    want = due if s else None
    if first != want or miss != want:
        raise AssertionError((first, miss, want))
    return runner, "".join(map(str, history)), first


def penta(p, b, ops, *, edits=(), backend="auto"):
    """Recheck two physical generated heads on the mounted six-command example."""
    if p not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    left = "".join(str(bit(134-i)) for i in range(143))
    raw = bits(512*(7863-644*b-2*p)+4, 22)
    source = Row("01011000"+raw, 0, left)
    result = replay(source, 7090, 6, ops, edits=edits, backend=backend,
                    contacts=((187, 204, b), (1323, 1334, p | b)))
    if result[1][0] != str(1-(p | b)):
        raise AssertionError("generated singleton was not loaded")
    return result


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("ops", nargs="*", help="pairs of hexadecimal opcode and binary operand")
    cli.add_argument("--source", default="1")
    cli.add_argument("--penta", choices=("00", "01", "10", "11"))
    cli.add_argument("--tick", type=int, default=0)
    cli.add_argument("--site", type=int, default=0)
    cli.add_argument("--flip", action="append", default=[], help="zero-based index followed by s or d")
    args = cli.parse_args()
    program = [(int(x[0], 16), int(x[1])) for x in (args.ops or ["81", "61", "61"])]
    edits = [(int(x[:-1]), x[-1]) for x in args.flip]
    if args.penta:
        print(penta(*map(int, args.penta), program, edits=edits))
    else:
        print(replay(Row(args.source), args.tick, args.site, program, edits=edits))
