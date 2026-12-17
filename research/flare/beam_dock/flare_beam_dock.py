"""Replay a genuine selected moving command and a stationary Flare break.

These small replays use the Quiet moving source and a short return distance.
The exact 35-block target theorem uses TrackUniform with enormous distances.
Each command requires its own installation and strict-past preparation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import schedule
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.track.beacon.track_beacon import walk


def prepare(z, t, contact):
    """Preserve all source rays starting at the moving contact ray.

    One bit per time on each of two strict-past rays is packed into a
    Python integer. Solve for each preceding ray by suffix XOR.
    """
    if t < 0 or contact < 32*t+13 or (38+contact+39*t) % 143 != 124:
        raise ValueError("contact needs room for preimages and Flare phase 124")
    a = b = 0
    u = z
    for j in range(t):
        a |= (u & 1) << j
        b |= ((u >> 1) & 1) << j
        u ^= (u >> 1) | (u >> 2)
    size = 31*t
    west = bytearray(size)
    shifts = tuple(1 << k for k in range(max(0, (t-1).bit_length())))
    mask = (1 << t)-1
    for i in range(size-1, -1, -1):
        v = a | b
        for s in shifts:
            v ^= v >> s
        if bit(124+i-size):
            v ^= mask
        a, b = v, a
        west[i] = 48+(a & 1)
    start = contact-32*t
    left = "".join(str(bit(38+start-j-1)) for j in range(143))
    return Row(west.decode("ascii")+f"{z:b}"[::-1], start, left)


@dataclass(frozen=True)
class Reading:
    command: int
    tick: int
    site: int
    heads: str
    alarm: int | None
    changed_alarm: int | None
    through: int
    backend: str


def run(tape, rules, command, *, backend="auto", margin=0):
    if not tape or command < 2 or command > 19 or margin < 0:
        raise ValueError("need nonempty input, command 2..19 and nonnegative margin")
    p = schedule(tape, rules, command)
    t = p.tick+1
    if p.rank < 7:
        raise ValueError("not enough room on the eastern rays")
    base = 32*t+13+margin
    a = base+(86-base-39*t) % 143
    d = a-t+p.rank
    z = int(f"{walk(3, p.start):0{p.rank+1}b}"[-p.rank-1:][::-1], 2)
    x = prepare(z, t, a)
    windows = [(k, d+j, 1) for k, j, _ in p.prior]+[(t, a-12, 18)]
    _, cells = sample(x, windows, backend)
    trail = "".join(cells[:-1])
    if trail != "".join(str(q) for _, _, q in p.prior):
        raise AssertionError("earlier command changed")
    if (cells[-1][:12] != "".join(str(bit(k)) for k in range(112, 124)) or
            cells[-1][13:] != "00000"):
        raise AssertionError(("aperture", cells[-1]))
    heads = trail+cells[-1][12]
    word = tape
    for i, b in enumerate(heads):
        if not word or b != word[0]:
            raise AssertionError(("raw command", i, b, word))
        word = word[1:]+(rules[i % len(rules)] if b == "1" else "")
    end = t+2*a-1
    name, alarm = first(x, "00", end, backend, site=2, vertical=True)
    _, changed = first(x, "00", end, backend, site=2, vertical=True, flip=(t, a))
    expect = (end, None) if heads[-1] == "1" else (None, end)
    if (alarm, changed) != expect:
        raise AssertionError(("alarm", alarm, changed, expect))
    return Reading(command, t, a, heads, alarm, changed, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="0", choices=("0", "1"))
    p.add_argument("--command", type=int, choices=range(2, 11), default=10)
    args = p.parse_args()
    print(run(encode(args.word), track("1").program.rules, args.command))
