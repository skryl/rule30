"""Every-tick physical replay for three literals, four-stage turns and one 01 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.far.watch_far import pack
from research.watch.program.watch_program import STABLE, WALL
from research.watch.stagger.watch_stagger import WORDS, commands
from research.watch.store.watch_store import left_cone

TEXT = bytes.maketrans(b"\0\1", b"01")

# Indexed by truth table, with input number x + 2*y + 4*z.
BASES = (
  0x1a55, 0x697d, 0xf1bacd, 0x39f7b5, 0x11c4fd, 0x18a97d, 0x2139ed35, 0x788af5,
  0x70f541, 0xe98e685, 0x788a85, 0x4d9f7b5, 0x389a6cd, 0x1d10f8bd, 0x2049fa85, 0x4c966cd,
  0xaa81, 0x9d681, 0xf83025, 0x81c4a5, 0x1be81, 0x118b5, 0x4f9e97d, 0x121e97d,
  0x4e837b5, 0x1c8b9b5, 0x210b9b5, 0x79b9b5, 0x1382c95, 0x410475, 0x799ac95, 0x1c018fb5,
  0x54b5, 0x1102ea5, 0x8328d, 0x1966cd, 0x13f9ac95, 0xf800b44d, 0x400e755, 0x4815ef5,
  0x194141, 0x7895ef5, 0x15f25, 0x1019f0d, 0x20911cd, 0x11e0d8a5, 0x25811cd, 0x3f01841,
  0xe94d8d, 0x220df95, 0x1e03ecd, 0x81457d, 0x91eef5, 0x8110475, 0x428d7b5, 0x401f475,
  0x7b9d1cd, 0xf30bacd, 0x8503ef5, 0x879b9b5, 0x115aa5, 0x26890475, 0x210285, 0x12085,
  0x12081, 0x91c75, 0x1193a4d, 0x381d475, 0xcdbd, 0xa97d, 0x849a515, 0x7879b5,
  0x3de0bb85, 0x779e2b5, 0x113455, 0x909d475, 0xe108ca5, 0x1f1e2b5, 0x1240c24d, 0x3f9d475,
  0x97181, 0x93e85, 0x75964b5, 0x8e19475, 0x5681, 0x5081, 0x380e185, 0x11508d,
  0x26c95ef5, 0x419e2b5, 0x134481f95, 0xe409f0d, 0x2618515, 0x115475, 0x39609f0d, 0x1c09f0d,
  0x913185, 0x7b99f0d, 0x10201e65, 0x7a8ec95, 0x240b44d, 0x1d04c75, 0x238c34d, 0x128ec95,
  0x3f158a5, 0x2495ef5, 0x1e14b55, 0x1c81da4d, 0x4213a4d, 0x2104c75, 0x8958a5, 0x40ec95,
  0x1e106cd, 0xe85475, 0x881f95, 0x389064d, 0x2083475, 0x3475, 0x962b5, 0x989ba5,
  0x1213a4d, 0x88d475, 0xe216c95, 0x789f0d, 0x715f95, 0x109f9b5, 0x1088c75, 0x11e85,
  0x114cd, 0x22114a5, 0x803f41, 0x10106cd, 0x38906cd, 0x8e1f581, 0x23b9da85, 0x1108fb5,
  0x815c95, 0x9782d85, 0xb615, 0x4b906cd, 0x20b90d, 0x1d297855, 0x811106cd, 0xf94a85,
  0x4e82c95, 0x9c145b5, 0x3f90be95, 0x101475, 0x106140b5, 0x10a7d, 0x9d122b5, 0x425837b5,
  0x400f3b5, 0x1cb8f3b5, 0x3a0238d, 0x10a87a4d, 0x4cc9d185, 0x1085475, 0x1f01475, 0x24840b5,
  0x195f25, 0xe683ecd, 0x104141, 0x969b185, 0x1f1ac95, 0x9596185, 0x1109ac95, 0xef05475,
  0x84141, 0x211ee65, 0x4141, 0x704035, 0xf1ac95, 0x3a305475, 0xf1e6cd, 0x1c91265,
  0x259decd, 0x9f85a4d, 0x1c1851cd, 0x10d94b55, 0x404c75, 0x1f05475, 0x3f122b5, 0x892f0d,
  0x209038d, 0x70c8a5, 0xbacd, 0x23884cd, 0x418c24d, 0x4a07a4d, 0x3a02065, 0x914fa5,
  0x106cd, 0x90114cd, 0x1e157b5, 0x3912c95, 0x858c24d, 0x192f0d, 0x838c24d, 0x219d94d,
  0x729d995, 0x781c95, 0x21586c95, 0x92081f25, 0x78c4a5, 0x128e4b5, 0x13184cd, 0x3f1e2b5,
  0x1c851f5, 0x80145b5, 0x2281f95, 0xe90475, 0x81b9b5, 0x113a5, 0x197815, 0xf1f475,
  0x3880f3b5, 0x8a040b5, 0x1f87a4d, 0x4987a4d, 0x431b9b5, 0x2040b5, 0x701475, 0x91f475,
  0x4187acd, 0x4199f0d, 0x4c81e65, 0x7b0238d, 0x1f962b5, 0x21f475, 0x904c75, 0x70962b5,
  0x8908035, 0x9284c75, 0x13135, 0x1394fa5, 0x4a07acd, 0x39840b5, 0x12962b5, 0xa0d5,
  0x104881cd, 0x3990475, 0xea88fb5, 0x1c93475, 0x83475, 0x92f0d, 0x4496c95, 0x205475,
  0x4e48bacd, 0x184c75, 0x86154c1, 0x1e01475, 0x7962b5, 0xe040b5, 0x110a485, 0x9c65)


@lru_cache(maxsize=8)
def rail(n, full):
    width = 31*(60*n+209) if full else 120*n+419
    return left_cone(commands(4*n+1, ""), width)[::-1].translate(TEXT).decode()


def encode(n, x, y, z, *, gate=None, full=True):
    if n < 0 or any(b not in (0, 1) for b in (x, y, z)):
        raise ValueError("expected a nonnegative turn count and three bits")
    if gate is None:
        payload = 0x6655 | x << 1 | y << 19 | z << 11
    elif 0 <= gate < 256:
        payload = BASES[gate] | x << 1 | y << 17 | z << 18
    else:
        raise ValueError("expected an eight-bit operation")
    left = rail(n, full)
    word = pack(4*n+9, payload)
    return Row(left + f"{word:b}"[::-1], 1-len(left), WALL.translate(TEXT).decode(), "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    offset: int
    turns: int
    edited: tuple | None
    answer: int
    first: int | None
    through: int


def replay(n, x, y, z, backend="auto", *, gate=None, change=None, project=None, full=False):
    """For the special comparator add one turn before the common clock."""
    row = encode(n, x, y, z, gate=gate, full=full)
    offset = 1+12*(4*n+9)
    through = 120*n+418
    start = 150 if gate is None else 270
    turns = n + int(gate is None)
    value = int(x == y != z) if gate is None else (gate >> (x+2*y+4*z)) & 1
    flip = None
    expected = value
    if project is not None:
        if change is not None:
            raise ValueError("choose at most one diagnostic")
        j, angle = project
        if angle not in range(4) or j < 0 or 4*j+angle+4 > 4*turns:
            raise ValueError("expected a phase 0..3 and four remaining crossings")
        edit = 4*j+angle
        flip = (start+30*edit, 1+12*(4*turns-edit)+17)
        expected = (1-x, 0, x, 1)[angle]
    elif change is not None:
        if not 0 <= change < turns:
            raise ValueError("change requires at least one remaining turn")
        pin = 17 if x == value else 21
        edit = 4*change
        flip = (start+120*change, 1+48*(turns-change)+pin)
        expected = 1-value

    windows = [(t, 0, 3) for t in range(through+1)]
    visits = [(start+30*i, 1+12*(4*turns-i), 43) for i in range(4*turns+1)]
    windows += visits + [(0, offset, 33), (through, 1, 13)]
    if gate is None:
        windows.append((15, offset, 23))
    windows.sort()
    device, values = sample(row, windows, backend, flip=flip)
    obs = dict(zip(windows, values))
    inputs = obs[0, offset, 33]
    pins = (1, 19, 11) if gate is None else (1, 17, 18)
    if tuple(int(inputs[i]) for i in pins) != (x, y, z):
        raise AssertionError("wrong literal locations")
    if gate is None:
        early = obs[15, offset, 23]
        if tuple(int(early[i]) for i in (0, 8, 22, 11)) != (x, x ^ z, y ^ z, value):
            raise AssertionError(("unexpected comparison", early))

    for i, window in enumerate(visits):
        r = i - edit if flip else 0
        if 1 <= r < 4:
            continue
        pair = (x+2*(expected if r >= 4 else value)+i) % 4
        low = pair & 1
        high = pair >> 1
        bits = obs[window]
        if int(bits[::-1], 2) != WORDS[1][pair]:
            raise AssertionError(("register class", window, pair, bits))
        if tuple(int(bits[j]) for j in (17, 21, 22, 35)) != (1-low, low, low, high):
            raise AssertionError(("digit copies", window, bits))

    answer = int(obs[through-60, 0, 3][2])
    first = next((t for t in range(through+1) if obs[t, 0, 3][:2] == "01"), None)
    terminal = int(obs[through, 1, 13][::-1], 2)
    if answer != expected or first != (through-59 if expected else None):
        raise AssertionError((answer, first, expected))
    if not expected and terminal not in STABLE:
        raise AssertionError(("no certified silent prefix", terminal))
    return Trace(device, offset, turns, flip, answer, first, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("xyz", choices=[f"{i:03b}" for i in range(8)])
    parser.add_argument("--gate", type=lambda s: int(s, 0))
    diagnostics = parser.add_mutually_exclusive_group()
    diagnostics.add_argument("--change", type=int)
    diagnostics.add_argument("--project", type=int, nargs=2, metavar=("TURN", "PHASE"),
                             help="phase 0,1,2,3 selects NOT x, zero, x, one")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.n, *map(int, args.xyz), args.backend,
                 gate=args.gate, change=args.change, project=args.project, full=args.full))
