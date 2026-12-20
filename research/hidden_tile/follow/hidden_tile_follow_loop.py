"""Read a fixed loop of eleven physical writes on the activated relay."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.hidden_tile.relay.hidden_tile_relay import install


# Each tuple gives ticks, moving displacement, two entry positions from
# the old target, and the two fixed inversion flags.
OPS = (
    (7, 9, 3, 1, 0, 1),
    (10, 7, 3, 6, 0, 0),
    (4, 5, 6, 4, 0, 0),
    (3, 6, 3, 4, 0, 1),
    (5, 8, 6, 1, 1, 0),
    (4, 5, 6, 4, 0, 0),
    (5, 7, 1, 6, 1, 0),
    (10, 14, 3, 7, 0, 1),
    (3, 2, 3, 1, 0, 1),
    (3, 1, 2, 3, 0, 0),
    (14, 14, 2, 1, 0, 1),
)

# Read fifteen bits starting four sites east of the address, low bit west.
PATTERNS = (
    (22982, 24358, 31174, 32550),
    (4657, 6705, 21041, 23089, 27185),
    (244, 2420, 6516, 6778, 6874, 7802, 10612, 11898, 12532, 13684, 15482, 15732,
     16628, 18804, 21626, 23162, 23258, 24820, 26996, 30068, 31866, 32116, 32378),
    (2042, 3526, 4038, 6138, 8134, 8954, 11002, 12230, 13254, 14394, 15814,
     17146, 19194, 22522, 22586, 23494, 24518, 25338, 25542, 28614, 31686, 32710),
    (3394, 4162, 5442, 12610, 15682, 19778, 21826, 24898, 27970),
    (1244, 13532),
    (5061, 21445),
    (11066,),
    (13658,),
    (10886,),
    (10978,),
)
DECODE = {p: i for i, group in enumerate(PATTERNS) for p in group}


def packed():
    """The table in HiddenFollowLoopTag.lean, including explicit keys."""
    assert len({p % 449 for p in DECODE}) == len(DECODE)
    return hex(sum((p+1+(i << 16)) << (20*(p % 449)) for p, i in DECODE.items()))


class Gate(NamedTuple):
    time: int
    site: int
    opcode: int
    address: int
    entries: tuple[int, int]
    old: int
    new: int


def trace(word, cycles, backend="auto"):
    """Read a narrow spacetime strip, then follow only its local tags."""
    if cycles < 1:
        raise ValueError("a positive cycle count is required")
    row = install(word)
    stop = 80 + 68*cycles
    windows = [(t, 30-10*((t-80)//68), 60) for t in range(80, stop+1)]
    name, strip = sample(row, windows, backend)
    t, p = 80, 62
    events = []
    for _ in range(11*cycles):
        start = p - windows[t-80][1]
        line = strip[t-80]
        opcode = DECODE[int(line[start+4:start+19][::-1], 2)]
        d, m, u, v, s, z = OPS[opcode]
        a = int(line[start])
        left = int(line[start-m+u]) ^ s
        right = int(line[start-m+v]) ^ z
        old = int(line[start-m])
        new = int(strip[t+d-80][p+d-m-windows[t+d-80][1]])
        if left == right or new != old ^ (right if a else left):
            raise AssertionError("invalid write")
        if opcode == 7 and line[start+8:start+15] != "1100110":
            raise AssertionError("missing relay marker")
        events.append(Gate(t, p, opcode, a, (left, right), old, new))
        t += d
        p += d-m
    if (t, p) != (stop, 62-10*cycles):
        raise AssertionError("wrong return position")
    return name, events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--cycles", type=int)
    args = parser.parse_args()
    cycles = args.cycles if args.cycles is not None else len(args.word)+1
    backend, events = trace(args.word, cycles)
    print(backend, len(events), "fixed writes")
    print("tick  site    address sequence  output sequence")
    for i in range(0, len(events), 11):
        group = events[i:i+11]
        addresses = "".join(str(e.address) for e in group)
        outputs = "".join(str(e.new) for e in group)
        print(f"{group[0].time:4} {group[0].site:5} {addresses:>19} {outputs:>16}")


if __name__ == "__main__":
    main()
