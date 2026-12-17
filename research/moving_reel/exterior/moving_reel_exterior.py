"""Build the full common-background patch for a generated three-cell return."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SPIN, compile_table, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.chain.moving_reel_chain import encoded
from research.moving_reel.contact.moving_reel_contact import SITE, TICK
from research.moving_reel.loop.moving_reel_loop import COMMAND, NOZZLE, TABLE, profile, successor
from research.moving_reel.sweep.moving_reel_sweep import block, pairs, rail
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


def tick(s):
    n = len(s)
    return "".join(str(int(s[j-1]) ^ (int(s[j]) | int(s[(j+1) % n]))) for j in range(n))


@lru_cache(maxsize=1)
def phases():
    patch, period = profile()
    if len(patch) != 2430 or len(period) != 9346:
        raise AssertionError("unexpected western profile")
    a = period[::-1]
    b = tick(a)
    if tick(b) != a[-1334:]+a[:-1334]:
        raise AssertionError("the period did not translate")
    for s in (a, b):
        if not all("010" in s[i:i+57] for i in range(0, 73*128, 73)):
            raise AssertionError("missing synchronization mark")
    return a, b


def background(i):
    return phases()[1][(i+444) % 9346]


def west(modes, width, backend):
    """Recover the part of the western tape required at the first station."""
    patch, period = profile()
    n = len(modes)
    x = 0
    for m in modes:
        x = _evolve((x << 22) | COMMAND[int(m)], 14)
    length = width-22*n-len(patch)
    if length < 0:
        raise ValueError("insufficient tape width")
    target = (period*((length+9345)//9346))[:length][::-1]+patch
    if not n:
        return target
    return preload(target+word(x, 22*n), 14*n, (0,), backend)


def board(bits, modes="", backend="auto"):
    if len(binary(bits)) != 5 or (modes and not binary(modes).startswith("0")):
        raise ValueError("supply five letters and an optional mode word beginning with zero")
    a, b, c, d, e = map(int, bits)
    phase = d ^ e
    fs = block(b, c, d)+block(c, d, e)[:-1]+(TABLE[phase],)
    qs = tuple(q for f in fs for commands, _ in compile_table(f) for q in commands)
    n = len(modes)
    # Extra cells check one full period inside the guaranteed common exterior.
    radius = 50003+8*n+132*(TICK+14*n)
    goal = west(modes, radius+9346-(TICK-SITE), backend)
    q = NOZZLE[phase]
    if goal[-4:] != "1111":
        raise AssertionError("incorrect launch header")
    border = tuple(_evolve(q, t) & 3 for t in range(15))
    launch = preload(goal[:-4], 15, border, backend)+word(q, 25)
    tape = load(qs+(SPIN, SPIN), launch, backend)
    cells = preload(tape, 80, pairs(), backend)
    if len(cells) != radius+9346-114:
        raise AssertionError("incorrect patch width")
    if any(cells[i] != background(i-radius-9346) for i in range(9347)):
        raise AssertionError("the reconstructed leftmost sites differ from the common phase")
    left = "".join(background(-radius-1-i) for i in range(9346))
    return Row(cells[9346:]+rail(a, b, c), -radius, left=left)

def replay(bits, modes="", count=100, backend="auto"):
    if count < 1:
        raise ValueError("supply a positive number of visits")
    row = board(bits, modes, backend)
    state = tuple(rule(*map(int, bits[i:i+3])) for i in range(3))
    windows, expected = [], []
    for j in range(count):
        m = int(modes[j]) if j < len(modes) else 0
        windows.append((TICK+14*j, SITE-8*j-22, 25))
        expected.append(word(COMMAND[m], 22)+encoded(*state))
        state = successor(*state, m)
    windows.append((TICK+14*count, SITE-8*count, 3))
    expected.append(encoded(*state))
    mode, seen = sample(row, windows, backend)
    if seen != expected:
        raise AssertionError(next((w, a, b) for w, a, b in zip(windows, expected, seen)
                                  if a != b))
    return mode, row.start, "".join(q[-1] for q in seen[1:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--modes", default="")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--count", type=int, default=100)
    args = parser.parse_args()
    print(*replay(args.bits, args.modes, args.count, args.backend))
