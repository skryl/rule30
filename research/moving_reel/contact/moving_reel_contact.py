"""Compute three neighboring Rule 110 cells and use them as independent inputs."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SPIN, compile_table, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.sweep.moving_reel_sweep import block, pairs, rail
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

KEY = (0x2FAC9, 0x2DF632)
RECODE = ((0, 0, 7, 6, 5, 0, 4, 3), (0, 0, 4, 3, 0, 5, 7, 6))
TICK, SITE = 103081, -47572


@lru_cache(maxsize=8)
def continuation(b, c, d, e, backend):
    phase = c ^ e
    fs = block(b, c, d) + block(c, d, e)[:-1] + (RECODE[phase],)
    qs = tuple(q for f in fs for command, _ in compile_table(f) for q in command)
    tape = load(qs+(SPIN, SPIN), word(KEY[phase], 25), backend)
    return preload(tape, 80, pairs(), backend)


def board(bits, backend="auto"):
    if len(binary(bits)) != 5:
        raise ValueError("supply five raw binary digits")
    a, b, c, d, e = map(int, bits)
    tape = continuation(b, c, d, e, backend)
    return Row(tape+rail(a, b, c), -114-len(tape))


def triple(f, g, h):
    return word(13, 4)+f"{h}{1-g}{1-f}"

def replay(bits, backend="auto", *, flip_first=False, assign=None):
    """Diagnostics flip after tick 11 or assign after observing tick 103081."""
    row = board(bits, backend)
    f, g, h = (rule(*map(int, bits[i:i+3])) for i in range(3))
    actual = (f ^ int(flip_first), g, h)
    if assign is not None and len(binary(assign)) != 3:
        raise ValueError("assignment needs three binary digits")
    assigned = actual if assign is None else tuple(map(int, assign))
    flips = [(11, -1)] if flip_first else []
    flips.extend((TICK, SITE+2-j) for j, (u, v) in enumerate(zip(actual, assigned)) if u != v)
    p = packet(4*actual[0]+2*g+h)
    windows = [(11, -1, 1), (92744, -42802, len(p)), (TICK, SITE-4, 7), (TICK+4, SITE, 1)]
    mode, seen = sample(row, windows, backend, flips=flips)
    expected = [str(f), p, triple(*actual), str(rule(*assigned))]
    if seen != expected:
        raise AssertionError(next((w, a, b) for w, a, b in zip(windows, expected, seen)
                                  if a != b))
    return mode, "".join(map(str, actual)), int(seen[-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flip-first", action="store_true")
    parser.add_argument("--assign")
    args = parser.parse_args()
    print(*replay(args.bits, args.backend, flip_first=args.flip_first, assign=args.assign))


if __name__ == "__main__":
    main()
