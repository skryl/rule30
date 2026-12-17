"""Fixed-duration Rule 30 operations on a generated state bit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import initial
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, line
from research.general.orbits.orbits import first, rewind, sample
from research.general.rule30.rule30 import Row


GLYPHS = {"0": 0x30C935DE, "I": 0x2BC7D974, "X": 0x076035DE, "1": 0x1A63FC80}
PULSES = {"0": 23, "I": 5, "X": 11, "1": 31}
TABLE = {"0": "00", "I": "01", "X": "10", "1": "11"}


def blocks(m):
    return 336*(m+1)+5*m


def read_time(m):
    return 56+280*m+70*336*(m+1)+14


def _eight_bits(code):
    """One inverse sweep across eight cells, supplied with a right pair."""
    state = code >> 8
    for j in reversed(range(8)):
        state = (state << 1) | (((code >> j) & 1) ^ bool(state & 3))
    return state & 255


_INVERSE = bytes(map(_eight_bits, range(1024)))


def _pull(delta, n, walls):
    """Rewind a finite perturbation, stored as XOR against the ether."""
    if not delta:
        return 0
    for d in reversed(range(n)):
        # Only bytes in the possible support need a new predecessor.
        lo = ((delta & -delta).bit_length()-19)//8
        hi = (delta.bit_length()+7)//8
        y = (delta ^ walls[(d+1) % 7]) >> (8*lo+1)
        target = (y & ((1 << (8*(hi-lo)))-1)).to_bytes(hi-lo, "little")
        prev = walls[d % 7]
        pair = (prev >> (8*hi)) & 3
        changed = bytearray(hi-lo)
        for i in reversed(range(hi-lo)):
            byte = _INVERSE[(pair << 8) | target[i]]
            changed[i] = byte
            pair = byte & 3
        base = (prev >> (8*lo)) & ((1 << (8*(hi-lo)))-1)
        delta = (int.from_bytes(changed, "little") ^ base) << (8*lo)
    return delta


@lru_cache(maxsize=32)
def stream(commands):
    """Encode the word with a fixed rewind time and a fixed glyph stride."""
    if not set(commands) <= GLYPHS.keys():
        raise ValueError("commands must be 0, 1, I or X")
    n = blocks(len(commands))
    width = 15*(n+4)
    walls = []
    for d in range(7):
        period = sum(int(line(d, i)) << i for i in range(15))
        walls.append(period*((1 << (width+15))-1)//32767)
    delta = 0
    r = 336*(len(commands)+1)
    for g in reversed(commands):
        delta = _pull(delta, 280, walls)
        delta ^= (GLYPHS[g] ^ (0x35DE*32769)) << (15*(r+3)+1)
        r += 5
    x = walls[0] ^ _pull(delta, 56, walls)
    j = 15*(n+1)+1
    x = (x & ~(((1 << 38)-1) << j)) | (0x77C657C1 << j)
    return f"{((x >> 1) & ((1 << width)-1)):0{width}b}"[::-1]


@lru_cache(maxsize=16)
def controller(m, gate="I", backend="auto"):
    if gate not in PULSES:
        raise ValueError("unknown output selector")
    t = read_time(m)
    pulses = "0111111"*(t//7)+f"{PULSES[gate]:06b}"[::-1]+"0"
    return rewind(pulses, "10", 6*len(pulses), backend)


def encode(commands, gate="I", backend="auto"):
    left = controller(len(commands), gate, backend)
    return Row(left+stream(commands), 1-len(left), "10", PERIOD)


def source(commands, gate="I", backend="auto"):
    m = len(commands)
    return initial(encode(commands, gate, backend), 6*(read_time(m)+7), blocks(m)+4)


class Report(NamedTuple):
    states: str
    phases: tuple[int, ...]
    first: int | None
    last_tick: int


def replay(commands, gate="I", backend="auto"):
    row = encode(commands, gate, backend)
    m = len(commands)
    n = blocks(m)
    queries = [(56+280*i, 15*(n-5*i)-29, 33) for i in range(m)]
    queries.append((56+280*m, 15*(n-5*m)+3, 1))
    _, words = sample(row, queries, backend)
    state = "0"
    states = state
    trace = ""
    for g, word in zip(commands, words):
        if int(word[:30][::-1], 2) != GLYPHS[g] or word[32] != state:
            raise AssertionError((g, state, word))
        pair = word[21]+word[27]
        if pair != TABLE[g]:
            raise AssertionError((g, pair))
        trace += pair+state
        state = pair[int(state)]
        states += state
    if words[-1] != state:
        raise AssertionError((state, words[-1]))
    t = read_time(m)
    _, hit = first(row, "01", t+64, backend)
    if hit != (t+6 if TABLE[gate][int(state)] == "1" else None):
        raise AssertionError((commands, gate, state, hit))
    return Report(states, tuple(27+15*int(b) for b in trace+state), hit, t+64)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="?", default="1XI")
    parser.add_argument("--gate", choices=GLYPHS, default="I")
    args = parser.parse_args()
    print(replay(args.commands, args.gate))
