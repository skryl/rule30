"""Growing register whose own low bits direct a physical turn.

Only the initial row is encoded. replay() monitors a single Rule 30
orbit and compares it with the arithmetic transition. Its pass bound
is a test parameter, never a component of the encoding.
"""
from argparse import ArgumentParser

from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row

CRUISE = 0x2A9C7F2A
BRAKE = 0x1E9C7F2A


def advance(w):
    """The logical transition, with site j+30 as low bit."""
    if w < 0:
        raise ValueError("expected a natural number")
    x = (w << 10) | 0x2A9
    for _ in range(11):
        x ^= (x >> 1) | (x >> 2)
    return x


def trigger(w):
    return w % 32 == 19 or w % 64 == 37 or w % 128 == 69


def seed(w):
    if w < 0:
        raise ValueError("expected a natural number")
    return Row(bits(CRUISE, 30) + bits(w, max(1, w.bit_length())), 19, WEST_TAIL)


def undo(w):
    """External right-to-left decoder, independent of the simulation."""
    for _ in range(11):
        x = 0
        for i in reversed(range(w.bit_length())):
            a = (w >> i) & 1
            b = (x >> (i+1)) & 3
            x |= (a ^ bool(b)) << i
        w = x
    if w & 1023 != 0x2A9:
        raise ValueError("word does not have a predecessor")
    return w >> 10


def replay(w, passes, *, backend="auto"):
    """Check every written bit, departure and one fixed two-site monitor.

    Return (backend, first trigger index, first monitor tick). None means
    no event within the checked prefix. An actual trigger extends the
    check through the guaranteed physical return.
    """
    if passes < 1:
        raise ValueError("expected at least one pass")
    row = seed(w)
    expected = {}
    turns = []
    event = None
    for n in range(passes):
        j, t = 19+n, 11*n
        on = trigger(w)
        front = BRAKE if on else CRUISE
        w = advance(w)
        # Check one full period behind the moving interface, its entire
        # new front and register, and the beginning of the empty suffix.
        text = strip(-137, 137) + bits(front, 30) + bits(w, w.bit_length()+8)
        expected[t+11, j+1-137, len(text)] = text
        expected[t+11, j+27, 1] = str(int(on))
        if on:
            event = n
            turns = [(t+142, j-12-137, 141), (t+153, j-11-137, 141)]
            until = t+153+65*((j-11+18)//19)
            break
    else:
        until = 11*passes
    taps = [(t, i, 1) for t in range(until+1) for i in (-137, 0)]
    windows = sorted(set(expected) | set(taps) | set(turns))
    name, values = orbits.sample(row, windows, backend)
    raw = dict(zip(windows, values))
    for key, word in expected.items():
        assert raw[key] == word, (key, word, raw[key])
    hit = next((t for t in range(until+1) if raw[t, -137, 1] != raw[t, 0, 1]), None)
    if event is None:
        assert hit is None
    else:
        west = strip(-137, 137) + bits(8, 4)
        assert any(raw[key] == west for key in turns)
        assert hit is not None and hit >= 11*(event+1)
    return name, event, hit


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=lambda s: int(s, 0))
    parser.add_argument("passes", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    runner, event, report = replay(args.input, args.passes, backend=args.backend)
    print(f"{runner}, trigger pass {event} (zero-based), first report {report}")
