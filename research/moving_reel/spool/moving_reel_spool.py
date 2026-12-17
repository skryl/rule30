"""One fixed-pin Rule 30 pass of a Track controller, with an output terminator."""
from argparse import ArgumentParser
from itertools import zip_longest
from typing import NamedTuple

from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import rows
from research.moving_reel.nine.moving_reel_nine import GAP, PULSE, encode
from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def compact(state):
    a = 9*state.pc
    bank = (a,)*(1 << state.x)+(a+1,)*(1 << state.y)
    return bank+(a+3,)+bank


def frames(table, word):
    """Install alternatives locally. No running parity or branch test."""
    mode = table[word[0]].kind
    out = [t for x in word for t in (None, x)]+[None, None]
    if mode == "broadcast":
        out.extend(None for x in word if table[x].flag)
    if mode != "halt":
        for x in word:
            c = table[x]
            if mode == "prefix" and c.flag:
                out.append(None)
            for pair in zip_longest(c.low, () if mode == "localStep" else c.high):
                out.extend(pair)
    return out+[len(table)]*2


def code(width, digit):
    return "0"*width if digit is None else "1"+format(digit, f"0{width-1}b")[::-1]


def orbit(alphabet, data, backend="auto", *, full=False):
    """Read every bit on a fixed cell, its repeats, and its Flare report."""
    width = (alphabet+1).bit_length()+1
    raw = "".join(code(width, digit) for digit in data)
    slots = []
    for b in raw:
        slots.extend([PULSE, GAP, GAP] if b == "1" else [GAP]*8)
    lo = -17-2816*len(raw) if full else -120-88*(len(raw)+width)
    row = encode(slots, lo)
    dates = [(88*i+j, x, size) for i in range(len(raw)+width)
             for j, x, size in ((0, -17, 1), (1, -17, 1), (2, -17, 1), (22, -2, 4))]
    name, values = sample(row, dates, backend)
    bits = "".join(values[::4])
    assert bits == raw+"0"*width
    assert values[::4] == values[1::4] == values[2::4]
    assert all((x == "0011") == (b == "1") for x, b in zip(values[3::4], bits))
    return name, tuple(int(bits[i+1:i+width][::-1], 2) if bits[i] == "1" else None
                       for i in range(0, len(bits), width))


def step(table, word):
    """Independent source transition on a nonempty ready input."""
    mode = table[word[0]].kind
    if mode == "halt":
        return ()
    flag = mode == "broadcast" and any(table[x].flag for x in word)
    out = []
    for x in word:
        c = table[x]
        if mode == "prefix":
            flag ^= c.flag
        out.extend(c.high if flag else c.low)
    return tuple(out)


class Pass(NamedTuple):
    backend: str
    frames: int
    result: tuple[int, ...]


def replay(table, word, backend="auto", *, full=False):
    data = frames(table, word)
    name, read = orbit(len(table), data, backend, full=full)
    assert read[1:2*len(word)+2:2] == tuple(word)+(None,)
    selected = tuple(x for x in read[::2] if x is not None)
    assert selected == step(table, word)+(len(table),)
    return Pass(name, len(data), selected[:-1])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--passes", type=int, default=1)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    start = State(0, args.x, args.y)
    validate(EXAMPLE, start)
    w = compact(start)
    for i in range(args.passes):
        p = replay(rows(EXAMPLE), w, full=args.full)
        print("Separate installation", i, p)
        w = p.result
        if not w:
            break
