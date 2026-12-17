"""Repeat three-input reads and two-pin resets on one Rule 30 orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.intake.forward_loom_braid_intake import program, west
from research.forward_loom.rejoin.forward_loom_rejoin import lead
from research.forward_loom.seam.forward_loom_seam import source
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

# Keys are truth tables. Bit 4*a+2*b+c is the answer to a,b,c.
COMMAND = {
    0: 66907, 1: 347912, 2: 175767, 8: 672435, 10: 854208, 11: 1097945,
    16: 2761845, 17: 696824, 19: 2220266, 20: 1070491, 21: 1294463, 23: 1453379,
    32: 798760, 33: 68759, 34: 1300391, 35: 2693312, 40: 1083596, 48: 2379619,
    51: 2315784, 53: 1070600, 55: 1502434, 64: 2386305, 66: 1461943, 68: 440835,
    69: 1583739, 70: 2599805, 76: 267675, 81: 695473, 84: 2384740, 85: 674607,
    87: 1214113, 93: 673821, 95: 911648, 102: 2609856, 103: 2871956, 111: 288960,
    116: 2713612, 117: 27356, 118: 3133010, 119: 435361, 125: 1351018, 127: 1391270,
    128: 1115547, 130: 1341935, 136: 433329, 137: 2691147, 138: 435044, 139: 2715439,
    140: 3693334, 152: 2872928, 153: 2607934, 154: 1692208, 159: 1418129, 160: 911482,
    162: 1382267, 168: 539110, 170: 499011, 171: 2385808, 180: 1091309, 185: 427912,
    186: 2140352, 187: 2164304, 188: 1111664, 189: 1450562, 191: 1143260, 202: 1069810,
    204: 2446747, 205: 3103196, 207: 2140048, 212: 1105310, 213: 1305939, 215: 984989,
    220: 2693505, 221: 1301978, 223: 487900, 232: 1125615, 234: 1294844, 235: 1069294,
    237: 269538, 238: 696506, 239: 344600, 244: 1098059, 245: 829878, 247: 687172,
    252: 3659272, 253: 1160209, 254: 74682, 255: 77594,
}
RESET = 2333109
PORT = {"a": (0, 10), "b": (0, 6), "c": (0, 0), "answer": (15, 1), "side": (15, -7)}


def station(a, b, c):
    return word(400+1024*a+64*b+c, 11)


def board(initial, modes, *, east="", right="0", finish=None, backend="auto"):
    """Supply three initial bits, then (truth, side, pin) per full round.
    Optional finish=(truth, side, suffix) stops at the stationary receiver.
    """
    modes = tuple(modes)
    if len(binary(initial)) != 3:
        raise ValueError("three initial bits required")
    if any(m not in COMMAND or p not in (0, 1) or s not in (0, 1) for m, p, s in modes):
        raise ValueError("each round needs a supported truth table and two bits")
    if finish is not None and (finish[0] not in COMMAND or finish[1] not in (0, 1)):
        raise ValueError("unknown final truth table or invalid side bit")
    y = width = ticks = start = 0
    target = ""
    for m, p, s in modes:
        y = _evolve((y << 22) | (COMMAND[m] ^ p), 15)
        y = _evolve((y << 22) | (RESET ^ s), 12)
        width += 44
        ticks += 27
    if finish is not None:
        m, p, suffix = finish
        y = _evolve((y << 22) | (COMMAND[m] ^ p), 15)
        width += 22
        ticks += 15
        start = 118+17*len(modes)
        target = west(suffix)+program(12, backend)
    tape = preload(target+word(y, width), ticks, (0,), backend) if ticks else ""
    return Row(tape+station(*map(int, initial))+binary(east), start-len(tape), right=right)


@dataclass(frozen=True)
class Round:
    tick: int
    site: int
    inputs: tuple[int, int, int]
    truth: int
    intermediate: tuple[int, int]
    saved: tuple[int, int, int]


@dataclass(frozen=True)
class Trace:
    backend: str
    rounds: tuple[Round, ...]
    final: tuple[int, int, int]
    arrival: int | None
    earlier_gap: int | None
    gap: int | None
    writes: int | None


def replay(initial, modes, *, east="", right="0", finish=None, flip=None, backend="auto"):
    """Optional diagnostic flip=(round index, 'a'|'b'|'c'|'answer'|'side')."""
    modes = tuple(modes)
    n = len(modes)
    row = board(initial, modes, east=east, right=right, finish=finish, backend=backend)
    start = 118+17*n if finish is not None else 0
    edit = None
    if flip is not None:
        i, port = flip
        if i not in range(n) or port not in PORT:
            raise ValueError("select a pin of a complete round")
        dt, dx = PORT[port]
        edit = 27*i+dt, start-17*i+dx
    windows = []
    for i in range(n):
        t, j = 27*i, start-17*i
        windows += [(t, j-22, 33), (t+15, j-29, 31)]
    windows.append((27*n, start-17*n, 11))
    arrival = None
    if finish is not None:
        m, p, suffix = finish
        arrival = 27*n+15
        windows.append((27*n, 96, 22))
        end = arrival+154+20*(len(suffix)+1)+64
        windows.extend((t, 0, 1 if t < arrival else 120 if t == arrival else 14)
                       for t in range(end+1))
    name, samples = sample(row, sorted(windows), backend=backend, flip=edit)
    raw = dict(zip(sorted(windows), samples))
    rounds = []
    a, b, c = map(int, initial)
    for i, (m, p, s) in enumerate(modes):
        t, j = 27*i, start-17*i
        if raw[t, j-22, 33] != word(COMMAND[m] ^ p, 22)+station(a, b, c):
            raise AssertionError(("entry", i))
        a ^= int(flip == (i, "a"))
        b ^= int(flip == (i, "b"))
        c ^= int(flip == (i, "c"))
        d = m >> (4*a+2*b+c) & 1
        if raw[t+15, j-29, 31] != word(RESET ^ s, 22)+word(18+256*d+p, 9):
            raise AssertionError(("read", i))
        saved = d ^ int(flip == (i, "answer")), p ^ int(flip == (i, "side")), s
        rounds.append(Round(t, j, (a, b, c), m, (d, p), saved))
        a, b, c = saved
    if raw[27*n, start-17*n, 11] != station(a, b, c):
        raise AssertionError("last station")
    earlier = gap = writes = None
    if finish is not None:
        m, p, suffix = finish
        if raw[27*n, 96, 22] != word(COMMAND[m] ^ p, 22):
            raise AssertionError("final read command")
        d = m >> (4*a+2*b+c) & 1
        if raw[arrival, 0, 120][111:120] != word(18+256*d+p, 9):
            raise AssertionError("writer entry")
        col = [raw[t, 0, 1 if t < arrival else 120 if t == arrival else 14] for t in range(end+1)]
        earlier = next((t for t in range(arrival) if col[t][0] == col[t+1][0] == "0"), None)
        gap = next((t for t in range(arrival, end) if col[t][0] == col[t+1][0] == "0"), None)
        slots, mark, _ = source(lead(d)+suffix)
        expected = None if mark is None else arrival+154+20*(len(slots)-63)
        if gap != expected:
            raise AssertionError(("detector", gap, expected))
        writes = 0
        for i, slot in enumerate(slots[63:]):
            if slot.emitted == "0001":
                if col[arrival+174+20*i][:4] != "0001":
                    raise AssertionError(("writer", i))
                writes += 1
    return Trace(name, tuple(rounds), (a, b, c), arrival, earlier, gap, writes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", nargs="?", default="000")
    parser.add_argument("--rounds", default="1:00,232:11,202:10,127:00,1:00,1:00",
                        help="comma-separated truth:side+pin pairs")
    parser.add_argument("--finish", metavar="SUFFIX")
    args = parser.parse_args()
    modes = [(int(m), int(p), int(s)) for m, (p, s) in
             (item.split(":") for item in args.rounds.split(","))]
    finish = None if args.finish is None else (1, 0, args.finish)
    print(replay(args.initial, modes, finish=finish))


if __name__ == "__main__":
    main()
