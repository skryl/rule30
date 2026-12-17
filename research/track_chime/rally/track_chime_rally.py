"""A fixed site receives the OR of an arbitrary array of initial contacts.

Commands are . for inactive, C for primary, R for retry. Logical Latch
agreement covers all inactive strings and any string with one primary.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import EAST, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack


def scale(n):
    s = 1
    while s < 8*(137*n+145):
        s *= 4
    return s


def output(w):
    return "0"+"".join("0100" if t == "1" else "0" for t in w)


def blocks(commands):
    stock = strip(23, 548)
    if set(commands)-set(".CR"):
        raise ValueError("expected ., C or R")
    tiles = {".": stock,
             "C": stock[:78]+"1"+stock[79:],
             "R": stock[:78]+"1"+stock[79:438]+"0"+stock[439:]}
    cap = strip(23, 525)+bits(EAST, 32)+"000"
    return "".join(tiles[c] for c in commands)+cap


@lru_cache(maxsize=8)
def suffix(n):
    """The same literal ending for every command string of this length."""
    s = scale(n)
    x = blocks("."*n)[2::4]
    y = output(x)
    offset = (1-len(y)) % 4
    y += "0"*offset
    adjust = 3-len(output(y[2::4])) % 4
    y += "0"*(4*adjust)
    u = len(y[2::4])
    p = y[2::4].count("1")
    b = s-p
    c = 2*s-1-u-b
    route = "0"*(offset+4*adjust)+"1"*b+"0"*(4*c)
    return "".join("00"+t+"0" for t in route)+"0"


def digits(commands):
    return blocks(commands)+suffix(len(commands))


def install(commands):
    w = digits(commands)
    literal = initial(latch("010"), pack(w))
    if not literal.data.startswith("10000001"+w):
        raise AssertionError("literal prefix")
    return Row(literal.data, 15, left=strip(15-137, 137)[::-1])


def terminal(commands):
    """Verify the two exact projections for a legal protocol instance."""
    s = scale(len(commands))
    y = output(digits(commands)[2::4])
    if len(y) != 8*s-3+3*commands.count("C"):
        raise AssertionError("wrong width")
    if commands.count("C") == 1:
        if y[::8*s] != "0":
            raise AssertionError("expected a singleton")
        return True
    if not set(commands)-{"."}:
        w = output(y[2::4])
        if len(w) != 5*s or w[2*s] != "1" or output(w[2*s::4*s]) != "00100":
            raise AssertionError("expected the live two-cycle")
        return False
    raise ValueError("the agreement theorem requires silence or exactly one primary")


def replay(commands, backend="auto"):
    """Physical OR on all strings, including those outside the logical protocol."""
    k = len(commands)-len(commands.lstrip("."))
    pin = 101+548*k
    deadline = 52+65*((pin-4)//19)
    windows = [(t, 0, 1) for t in range(deadline+1)]
    probes = [(0, 101+548*i, 1) for i in range(len(commands))]
    if k < len(commands):
        probes.append((4, pin-1, 4))
    order = sorted(windows+probes)
    engine, values = sample(install(commands), order, backend)
    cells = dict(zip(order, values))
    trace = "".join(cells[q] for q in windows)
    t = first(trace)
    if [cells[q] for q in probes[:len(commands)]] != ["0" if c == "." else "1" for c in commands]:
        raise AssertionError("pins")
    if k < len(commands):
        if cells[probes[-1]] != bits(8, 4) or t is None or t < pin:
            raise AssertionError("missing or early return")
    elif trace != "".join(strip(-25*i, 1) for i in range(deadline+1)):
        raise AssertionError("lost quiet plate")
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("commands", nargs="*", default=["....", "C...", "..CR", "...C", "R.C."])
    for commands in cli.parse_args().commands:
        result = terminal(commands) if not commands.strip(".") or commands.count("C") == 1 else "outside protocol"
        print(commands, "width", len(digits(commands)), "terminal", result,
              "raw engine and completion", replay(commands))
