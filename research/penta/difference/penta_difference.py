"""Replay the generated writes and single-site clock alarm for arbitrary pairs."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import CLOCK, MARKER
from research.general.orbits.orbits import first, sample
from research.penta.lever.penta_lever import follow
from research.penta.slant.penta_slant import TABLE
from research.general.rule30.rule30 import Row, binary

BASE = 0x71B9D6BC6E78AF150E2118C3884F7B82D3DECAB4D4B294FD2CA50DAC9B9D6B26E7884632E2118CB884632E2118CB884632EAD3DECAB4D4B294FD1CA53F4
LEFT_MASK = 3 << 183
RIGHT_MASK = 0xE00002B76200ADC0023894960E25258389496820002A08230000000000000
RAW = (185, 182, 179, 192, 177, 181, 189, 184, 180, 187, 178, 176,
       175, 194, 197, 174, 171, 201, 202, 196, 172, 183, 198, 186)
DISPLAY = (35, 38, 29, 41, 18, 43, 23, 37, 32, 36, 31, 30, 27, 34, 39, 42, 26, 15)
DATES = (1, 2, 8, 11, 14, 16, 21, 59, 62, 77, 90, 92, 97, 98, 99, 108, 114, 120)
FINISH = "0" + "1"*16 + "0" + "1"*8
BURST = "111111100"
SPACER = f"{BASE:0492b}"[::-1]


def control(x, y):
    return f"0111100{x}0{1-y}01101011100{1-x}0{y}"


def packet(x, y):
    return "010010" + "0"*(1+x-y) + "0101010010" + "0"*(1-x+y)


def source(u, v):
    if len(binary(u)) != len(binary(v)):
        raise ValueError("supply two binary words of equal length")
    return "".join(control(int(x), int(y)) for x, y in zip(u, v)) + FINISH


def install(tape):
    """Read just offsets 7 and 23 of each record in a well-formed tag input."""
    n = (len(binary(tape))-26)//24
    data = []
    for i in range(n):
        x = int(tape[24*i+7])
        y = int(tape[24*i+23])
        bits = BASE ^ (LEFT_MASK*x) ^ (RIGHT_MASK*y)
        data.append(SPACER + f"{bits:0492b}"[::-1])
    return Row("".join(data), 90, WORDS[0][::-1], SPACER*2)


def gate(i):
    return 582 + 984*i


def pin(i):
    return gate(i) + 185


def arrival(i):
    return 5202 + 6630*i


def beat(t):
    return str((CLOCK[t % 17] >> ((-7-t-90) % 26)) & 1)


def edit(u, indices):
    word = list(u)
    for i in indices:
        if not 0 <= i < len(word):
            raise ValueError("change index outside input")
        word[i] = str(1-int(word[i]))
    return "".join(word)


def generated(u, v):
    """Check raw append history and return the literal packets on the FIFO."""
    tape = source(u, v)
    n = len(tape)
    now = list(TABLE.states(tape, n+18*len(u)))
    result = []
    for i, (x, y) in enumerate(zip(u, v)):
        k = 24*(i+1)
        p = packet(int(x), int(y))
        result.append(p)
        if now[k][1] != tape[k:]+"".join(result):
            raise AssertionError(("append", i))
        phase, remaining = now[n+18*i+9]
        if phase != 1 or remaining[0] != p[9] or int(p[9]) != int(x != y):
            raise AssertionError(("generated head", i))
    if not now[n][1].startswith("".join(result)):
        raise AssertionError("incomplete first sweep")
    return result


def verify(row, u, v, indices):
    """Check both literal displays, including later reads following pin edits."""
    changed = edit(u, indices)
    written = generated(changed, v)
    obs = []
    for i, (x, y, p) in enumerate(zip(u, v, written)):
        j = gate(i)
        obs.extend((0, j+q, b) for q, b in zip(RAW, control(int(x), int(y))))
        obs.append((0, j+184, x+"0"+y))
        obs.append((1, pin(i), str(int(x != y))))
        obs.extend((t, j+178, b) for t, b in zip(DATES, p))
        obs.extend((151, j+151+q, b) for q, b in zip(DISPLAY, p))
    if not obs:
        return
    obs.sort()
    _, result = sample(row, [(t, j, len(b)) for t, j, b in obs],
                       flips=[(1, pin(i)) for i in indices])
    for trial, actual in zip(obs, result):
        if trial[2] != actual:
            raise AssertionError((trial, actual))


@dataclass(frozen=True)
class Trial:
    left: str
    right: str
    first_difference: int | None
    first_hit: int | None
    first_burst_end: int | None
    first_broken_beat: int | None
    halts: bool
    commands: int
    through: int
    backend: str


def replay(u, v, indices=()):
    """Run Rule 30 at all dates, with optional diagnostic tick-one inversions."""
    row = install(source(u, v))
    indices = tuple(indices)
    verify(row, u, v, indices)
    changed = edit(u, indices)
    flips = [(1, pin(i)) for i in indices]
    through = arrival(len(u))
    backend, horizontal = first(row, MARKER, through, site=-12, flips=flips)
    _, vertical = first(row, BURST, through, site=-7, vertical=True, flips=flips)
    _, readings = sample(row, [(t, -7, 1) for t in range(through+1)], flips=flips)
    broken = next((t for t, b in enumerate(readings) if b != beat(t)), None)
    commands, halts = follow(source(changed, v))
    diff = next((i for i, (a, b) in enumerate(zip(changed, v)) if a != b), None)
    prediction = None if diff is None else arrival(diff)
    trial = Trial(changed, v, diff, horizontal, vertical, broken,
                  halts, commands, through, backend)
    if not (prediction == horizontal == vertical == broken and
            halts == (prediction is not None)):
        raise AssertionError(trial)
    return trial


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("--flip", type=int, action="append", default=[],
                        help="invert station I's generated cell at tick 1", metavar="I")
    args = parser.parse_args()
    print(replay(args.left, args.right, args.flip))
