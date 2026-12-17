"""Trace an eight-tick output and its effect on every later packet."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.penta.print.penta_print import install, move, origin
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.general.recurrent.recurrent import _evolve

SWITCHED = ((2, 3, 3, 2, 1), (3, 3, 3, 2, 3))


def local(b, s, east):
    """Independent packed calculation at one contact with arbitrary east."""
    q, *tail = SLOTS[b]
    z = (east << 27) | (PACKETS[s] << 19) | q
    row = _evolve(z, 8)
    pulse = (row >> 10) & 1
    result = []
    for bit in (0, 1):
        x = _evolve(row ^ (bit << 10), 5)
        for a in tail:
            x = _evolve((x << 19) | a, 13)
        result.append(PACKETS.index(x & 255))
    return pulse, result


def replay(b, s, suffix, backend="auto"):
    """Two full cones from the same finite patch, toggling the output in one."""
    pins = move(s+1)+str(b)+suffix
    x = install(pins, backend)
    start = 196+8*39
    site = origin(len(pins))-18*8
    tap = start+8, site-1
    reads = [(*tap, 1)]
    reads += [(start+39*i, site-18*i-1, 9) for i in range(1, 2+len(suffix))]
    traces = []
    for flip in (None, tap):
        name, values = sample(x, reads, backend, flip=flip)
        assert "".join(w[0] for w in values[1:-1]) == suffix
        states = [PACKETS.index(int(w[1:][::-1], 2)) for w in values[1:]]
        traces.append(states)
    return name, int(values[0]), traces


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suffix", nargs="?", default="110001111000000011")
    args = parser.parse_args()
    for command in range(2):
        for phase in range(5):
            print(command, phase, *replay(command, phase, args.suffix))
