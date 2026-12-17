"""Independent shared contact blocks, fixed eight-rule program and site zero.

Each input bit controls exactly sixteen sites of its own block. There is
no companion copy after the guard. The terminal result is predicted early.
"""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import EAST, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack

PAYLOAD = "0"*31+"10"
OFF = strip(77, 548)
ON = "".join("0" if i < 139 and i % 4 == 2 else t for i, t in enumerate(OFF))
CHANGED = tuple(i for i, (x, y) in enumerate(zip(OFF, ON)) if x != y)
GUARD = strip(77, 60)+bits(EAST, 32)


def scale(n):
    if n < 0:
        raise ValueError("expected a nonnegative number of symbols")
    return 1 << (33*n).bit_length()


def digits(word):
    """All positions following the data blocks depend on length alone."""
    if set(word)-{"0", "1"}:
        raise ValueError("expected binary input")
    n = len(word)
    r = scale(n)
    stations = "".join(ON if c == "1" else OFF for c in word)
    left = 672*r-352-2480*n
    right = 48*r-3
    # Spread each field into its selected fourth cell, then one final zero.
    w = stations+GUARD+"0"*(4*left+2)+"1"+"0"*(4*right+2)
    if len(w) != 2880*r-1323-9372*n:
        raise AssertionError("width")
    return w


def install(word):
    w = digits(word)
    source = initial(latch(PAYLOAD), pack(w))
    if not source.data.startswith("1001"+w):
        raise AssertionError("literal header")
    return Row(source.data, 73, left=strip(73-137, 137)[::-1])


def core(word):
    """The first two binary sweeps and four exact halvings."""
    r = scale(len(word))
    tape = "0"+digits(word)[2::4].replace("1", PAYLOAD+"0")
    if len(tape) % 16:
        raise AssertionError("width at sweep two")
    w = tape[::16]
    if w != "0"*(42*r-33*word.count("1"))+"1"+"0"*(3*r-1):
        raise AssertionError("projected sentinel")
    return w


def terminal(word):
    p, w = 0, core(word)
    seen = set()
    while (p, w) not in seen:
        if len(w) == 1:
            return True
        seen.add((p, w))
        if not p:
            v = w[::2]
        else:
            v = "".join("0" if i % 2 == 0 else PAYLOAD if c == "1" else ""
                        for i, c in enumerate(w))
        p, w = p ^ (len(w) % 2), v
    return False


def replay(word, backend="auto"):
    """Raw stationary column and first marker through the full deadline."""
    k = len(word)-len(word.lstrip("0"))
    pin = 91+548*k
    deadline = 68+65*((pin-5)//19)
    windows = [(t, 0, 1) for t in range(deadline+1)]
    probes = [(0, 77+548*i, 548) for i in range(len(word))]
    if k < len(word):
        probes.append((20, pin-2, 4))
    order = sorted(windows+probes)
    engine, values = sample(install(word), order, backend)
    cells = dict(zip(order, values))
    if [cells[p] for p in probes[:len(word)]] != [ON if c == "1" else OFF for c in word]:
        raise AssertionError("contact block")
    trace = "".join(cells[p] for p in windows)
    t = first(trace)
    if terminal(word):
        if cells[20, pin-2, 4] != bits(8, 4) or t is None or t < pin:
            raise AssertionError("missing or early report")
    elif trace != "".join(strip(-25*i, 1) for i in range(deadline+1)):
        raise AssertionError("station departed from the quiet plate")
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("words", nargs="*", default=["0000", "1000", "0100", "0011", "0001", "1111"])
    for word in cli.parse_args().words:
        tape = core(word)
        print(word, "input width", len(digits(word)), "sweep six", len(tape),
              "sentinel", tape.index("1"), "engine and completion", replay(word))
