"""Regenerate all three physical Rule 110 inputs every fourteen ticks."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.reel.double_relay_reel import _profile
from research.hidden_tile.holly.hidden_tile_holly import SPIN, compile_table, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.chain.moving_reel_chain import encoded
from research.moving_reel.contact.moving_reel_contact import SITE, TICK, RECODE
from research.moving_reel.sweep.moving_reel_sweep import block, pairs, rail
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


COMMAND = (4190583, 599136)
NOZZLE = (0x2FACB, 0x2CD72)
TABLE = (RECODE[0], (0, 5, 0, 7, 0, 0, 0, 4))


def successor(a, b, c, mode=0):
    if mode and (c if b else a):
        raise ValueError("the alternate command needs a recurrent state")
    return 1-rule(a, b, c), (1-b) | c, (a ^ mode) & b & (1-c)


@lru_cache(maxsize=1)
def profile():
    """A single eventual western period shared by all eight incoming triples."""
    return _profile(COMMAND[0], 22, 14, 2436, 9346)


def direct(bits):
    if len(binary(bits)) != 3:
        raise ValueError("supply three binary digits")
    patch, left = profile()
    return Row(patch+encoded(*map(int, bits)), -len(patch), left=left)


@lru_cache(maxsize=4)
def lower(b, c, d, e, modes, backend):
    phase = d ^ e
    fs = block(b, c, d)+block(c, d, e)[:-1]+(TABLE[phase],)
    qs = tuple(q for f in fs for commands, _ in compile_table(f) for q in commands)
    x = 0
    for m in modes:
        x = _evolve((x << 22) | COMMAND[int(m)], 14)
    target = preload(word(x, 22*len(modes)), 14*len(modes), (0,), backend)
    if target[-4:] != "1111":
        raise AssertionError("incorrect launch header")
    q = NOZZLE[phase]
    border = tuple(_evolve(q, t) & 3 for t in range(15))
    exit_tape = preload(target[:-4], 15, border, backend)+word(q, 25)
    tape = load(qs+(SPIN, SPIN), exit_tape, backend)
    return preload(tape, 80, pairs(), backend)


def board(bits, modes, backend="auto"):
    if len(binary(bits)) != 5 or not binary(modes).startswith("0"):
        raise ValueError("supply five letters and a mode word beginning with zero")
    a, b, c, d, e = map(int, bits)
    tape = lower(b, c, d, e, modes, backend)
    return Row(tape+rail(a, b, c), -114-len(tape))

def replay(bits, modes, backend="auto", *, assign=None):
    """Start either on the direct periodic tape or from five raw letters."""
    if len(bits) == 3:
        if not modes or set(modes)-{"0"}:
            raise ValueError("use only mode zero on the direct periodic tape")
        row = direct(bits)
        t, site = 0, 0
        state = tuple(map(int, bits))
    else:
        row = board(bits, modes, backend)
        t, site = TICK, SITE
        state = tuple(rule(*map(int, bits[i:i+3])) for i in range(3))
    windows, expected, flips = [], [], []
    for j, m in enumerate(modes):
        windows.append((t, site-22, 25))
        expected.append(word(COMMAND[int(m)], 22)+encoded(*state))
        if not j and assign is not None:
            if len(binary(assign)) != 3:
                raise ValueError("supply three replacement letters")
            flips.extend((t, site+2-k) for k, w in enumerate(state) if w != int(assign[k]))
            state = tuple(map(int, assign))
        t, site = t+14, site-8
        state = successor(*state, int(m))
    windows.append((t, site, 3))
    expected.append(encoded(*state))
    mode, seen = sample(row, windows, backend, flips=flips)
    if seen != expected:
        raise AssertionError(next((w, a, b) for w, a, b in zip(windows, expected, seen)
                                  if a != b))
    states = tuple(f"{1-int(q[-1])}{1-int(q[-2])}{q[-3]}" for q in seen)
    return mode, states, "".join(q[-1] for q in seen[1:])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--modes", default="00000000")
    parser.add_argument("--assign")
    args = parser.parse_args()
    mode, states, output = replay(args.bits, args.modes, args.backend, assign=args.assign)
    print(mode, " ".join(states), output)


if __name__ == "__main__":
    main()
