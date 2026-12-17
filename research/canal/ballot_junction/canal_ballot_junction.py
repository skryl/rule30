"""Three-input Canal logic, cyclic-tag deletion, and repeated physical repair."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, _pair
from research.canal.ballot_repair.canal_ballot_repair import FRONT, HEAD, SECOND
from research.canal.ballot_screen.canal_ballot_screen import project
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT

PATCH = (3, 4, 9, 14)
MASKS = ("000", "100", "010", "001", "011")
FIRST = (0x24B51329C, 0x4B51329C)
OCCUPANCY = (0x2DE719C, 0xDE719C)
PAYLOAD = (0x1329C, 0x5329C)


def verify():
    """Allow arbitrary eastern bits at each step, independent of the tape."""
    for m in range(8):
        f = int(bool(m & 1) or m == 0)
        initial = 92, 44, 0xB43A3761B3 | (m << 41)
        project(initial, (106, 34, FIRST[f]))
        project(initial, (125, 26, OCCUPANCY[f]))
    for f in (0, 1):
        project((125, 26, OCCUPANCY[f]), (145, 19, PAYLOAD[f]))


def encode(bits, distance=1, east=None):
    """The two physical inputs are !p and q at B+1 and B+2."""
    p, q = _pair(bits)
    if distance < 1:
        raise ValueError("distance must be positive")
    data = list(RIGHT)
    data[0], data[1] = str(1-p), str(q)
    for j in PATCH:
        data[j-1] = str(1-int(data[j-1]))
    patch = "".join(data)
    if east is None:
        return Row(patch, 1+533*distance, LEFT, RIGHT)
    return Row(patch[:410], 1+533*distance, LEFT, east)


def _boot(k, window):
    a, b, c, d, e, f, g, h = window
    return (
        str(1-int(c))+d+a,
        str(1-int(e))+a+(g if b == "1" else ""),
        a+(b+a if c == "0" else "")+(f if d == "1" else ""),
        (c if g == "0" else "")+b+(a if f == "1" else "")+h,
        (a if d == "1" else "")+(g if h == "1" else "")+e,
        b+(a if b == "0" else "")+(h if f == "1" else ""),
        a+f+(c if f == "0" else ""),
        (a if g == "1" else "")+b,
    )[k]


def _reference(bits, e, pairs):
    tape = bits+"1"
    for k in range(9+3*len(pairs)):
        if k == 8 and e:
            assert tape in ("1", "01")
            tape = "1" if tape == "01" else "01"
        if k >= 9:
            n, j = divmod(k-9, 3)
            u, v = pairs[n]
            if j == 0 and u:
                assert tape in ("1", "01")
                tape = "1" if tape == "01" else "01"
            if j == 1 and v:
                assert len(tape) == 1
                tape = str(1-int(tape))
        yield tape
        if not tape:
            return
        tape = tape[1:] + (PROGRAM.rules[k % 3] if tape[0] == "1" else "")


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    flips: tuple[tuple[int, int], ...]
    generated: tuple[int, int, int]
    inlets: tuple[int, ...]
    empty: int | None
    contact: int | None
    ack: int | None


def replay(bits, switches="000", prefix="", final="00", distance=1, rounds=6,
           backend="auto", east=None):
    """Read one orbit with optional diagnostic flips on the generated cells."""
    if switches not in MASKS or rounds < 1:
        raise ValueError("use a supported control mask and positive round count")
    field = encode(bits, distance, east)
    n = len(binary(prefix))
    if 5+2*n > 13*distance:
        raise ValueError("the selected repair round is west of the receiver")
    e, u, v = map(int, switches)
    enabled = (bits != "11") ^ e ^ u ^ v
    if not enabled and (n or final != "00"):
        raise ValueError("the first empty tape precedes the requested repair")
    b = 533*distance
    pairs = [(u, v), (0, 0)] + [(int(j), int(j)) for j in prefix] + [_pair(final)]
    pairs += [(0, 0)]*max(0, rounds-len(pairs))
    flips = [(14, b-7)] if e else []
    boot = [(i, b-1, 8) for i in range(8)]
    eighth = (14, b-40, 34)
    blocks = []
    for k, (a, c) in enumerate(pairs):
        t, s = 33+258*k, b-41-82*k
        blocks.append(((t, s+1, 88), (t+20, s+1, 79), (t+96, s+1, 56)))
        if a:
            flips.append((t, s+26))
        if c:
            flips.append((t+20, s+19))
    horizon = max(1677*distance+420, blocks[-1][-1][0]+200)
    monitor = [(i, -3, 5) for i in range(horizon+1)]
    windows = sorted(boot + [eighth] + [q for block in blocks for q in block] + monitor)
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))

    # Same-tick samples precede a diagnostic flip. Complement only that raw cell.
    first = data[eighth]
    generated = (int(first[33]), int(data[blocks[0][0]][25]), int(data[blocks[0][1]][18]))
    assert generated == (int(bits == "11"), int(bits == "11") ^ e,
                         int(bits != "11") ^ e ^ u)
    assert int(first[::-1], 2) == FIRST[bits != "11"]
    commands = [(k, _boot(k, data[z])) for k, z in enumerate(boot)]
    commands.append((14, (first[32] if generated[0] ^ e else "")+first[30]))
    inlets = []
    for k, ((x, y, z), (a, c)) in enumerate(zip(blocks, pairs)):
        r, s, w = data[x], data[y], data[z]
        if k >= 2:
            inlets.append(int(r[::-1], 2))
            assert inlets[-1] == HEAD and int(s[::-1], 2) == SECOND[a]
            if a == c:
                assert int(w[::-1], 2) == FRONT[a]
        zero = (r[24] if int(r[25]) == a else "")+r[23]
        one = str(int(s[18]) ^ c)
        two = w[1] if w[0] == "1" else ""
        commands.extend(((x[0], zero), (y[0], one), (z[0], two)))
        if not two:
            break
    assert [word for _, word in commands] == list(_reference(bits, e, pairs))
    empty = None if commands[-1][1] else len(commands)-1
    column = "".join(data[w][0] for w in monitor)
    start = column.find("1001")
    ack = None if start < 0 else start+3
    contact = next((i for i, w in enumerate(monitor) if data[w][3:] == "01"), None)
    if empty is None:
        assert ack == 8+1677*distance and contact == 1677*distance
    else:
        assert ack is None and contact is None
    return Trace(runner, tuple(commands), tuple(flips), generated, tuple(inlets),
                 empty, contact, ack)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="two symbols before the last 1")
    parser.add_argument("--switches", choices=MASKS, default="000",
                        help="diagnostic flags for commands 8 through 10")
    parser.add_argument("--prefix", default="", help="matched repair pairs after command 14")
    parser.add_argument("--final", default="00", help="two-bit final repair mask")
    parser.add_argument("--distance", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--east", help="replace the eastern tail beginning at B+411")
    args = parser.parse_args()
    verify()
    result = replay(**vars(args))
    for k, (date, tape) in enumerate(result.commands):
        print(f"{k:3}  tick {date:6}  {tape or 'ε'}")
    print(f"{result.runner}  raw cells {result.generated}  flips {result.flips}  "
          f"empty {result.empty}  contact {result.contact}  acknowledgment {result.ack}")
