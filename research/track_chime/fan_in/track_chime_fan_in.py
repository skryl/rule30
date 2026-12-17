"""Unrestricted OR on one fixed eight-rule Latch, with a site-zero report.

Each bit has a pair of physical contacts and a separate repeated block in
the literal input. The stationary alarm is an early prediction.
"""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row
from research.track_chime.rally.track_chime_rally import blocks
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack


def powers(n):
    """The least powers of four satisfying the two layout inequalities."""
    if n < 0:
        raise ValueError("expected a nonnegative length")
    b = r = 1
    while b < 548*n+561:
        b *= 4
    while r <= 3*n:
        r *= 4
    return b, r


def plates(word):
    if set(word)-{"0", "1"}:
        raise ValueError("a binary vector is required")
    return blocks(word.replace("0", ".").replace("1", "R"))


def output(w):
    return "0"+w.replace("1", "0100")


def suffix(word):
    """All padding and all bit offsets depend only on vector length."""
    n = len(word)
    b, r = powers(n)
    a = len(output(plates("0"*n)[2::4]))
    repeat = "".join(t*b for t in word)
    return ("0"*(b-a)+repeat+"0"*(b*(2*r-n-1)-1)+"1"+"0"*(b*(3*r)-3))


def digits(word):
    base = plates(word)
    end = suffix(word)
    expanded = bytearray(b"0"*(4*len(end)+1))
    expanded[2::4] = end.encode()
    return base+expanded.decode()


def install(word):
    w = digits(word)
    source = initial(latch("010"), pack(w))
    if not source.data.startswith("10000001"+w):
        raise AssertionError("literal prefix")
    return Row(source.data, 15, left=strip(15-137, 137)[::-1])


def core(word):
    b, r = powers(len(word))
    evolved = output(digits(word)[2::4])
    # This stride exactly composes log2(b) even-length halvings.
    if len(evolved) % b:
        raise AssertionError("wrong first width")
    w = evolved[::b]
    k = word.count("1")
    if w != "0"*(2*r+3*k)+"1"+"0"*(3*r-1):
        raise AssertionError("misplaced sentinel")
    return w


def terminal(word):
    """Continue the actual binary sweeps to a singleton or a repeated state."""
    p, w = 0, core(word)
    seen = set()
    while (p, w) not in seen:
        if len(w) == 1:
            return True
        seen.add((p, w))
        if not p:
            v = w[::2]
        else:
            v = "".join("0" if i % 2 == 0 else "010" if c == "1" else ""
                        for i, c in enumerate(w))
        p, w = p ^ (len(w) % 2), v
    return False


def replay(word, backend="auto"):
    """Inspect every tick of the ordinary Rule 30 orbit through the deadline."""
    k = len(word)-len(word.lstrip("0"))
    pin = 101+548*k
    deadline = 52+65*((pin-4)//19)
    windows = [(t, 0, 1) for t in range(deadline+1)]
    probes = [(0, 101+548*i, 1) for i in range(len(word))]
    complements = [(0, 461+548*i, 1) for i in range(len(word))]
    order = sorted(windows+probes+complements+([(4, pin-1, 4)] if k < len(word) else []))
    engine, values = sample(install(word), order, backend)
    cells = dict(zip(order, values))
    if "".join(cells[p] for p in probes) != word:
        raise AssertionError("pins")
    if any(cells[p] == cells[q] for p, q in zip(probes, complements)):
        raise AssertionError("balanced contact")
    trace = "".join(cells[q] for q in windows)
    t = first(trace)
    if terminal(word):
        if cells[4, pin-1, 4] != bits(8, 4) or t is None or t < pin:
            raise AssertionError("missing or early return")
    elif trace != "".join(strip(-25*i, 1) for i in range(deadline+1)):
        raise AssertionError("lost quiet plate")
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("words", nargs="*", default=["0000", "1000", "0011", "0001", "1111"])
    for word in cli.parse_args().words:
        signal = core(word)
        print(word, "input length", len(digits(word)), "core length", len(signal),
              "sentinel", signal.index("1"), "engine and completion", replay(word))
