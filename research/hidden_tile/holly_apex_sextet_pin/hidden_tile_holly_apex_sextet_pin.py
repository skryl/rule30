"""The live six-record decision cell and an independent one-bit receiver."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_apex_sextet.hidden_tile_holly_apex_sextet import PERIOD, PROBES, TURN, capture, certificates, prefix, stamp
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board as bridge, station
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE, supply as leave

PIN = (1282, 245)
CONTEXT = (386, 493, 506)
FACE = 0x38B50E84CA4191B18531886E61C9F7795A02CA42CEB715F6
CLOCK = 0x66CCE6636E66666665B358CC39959B0E56CC336330E5B0E58D98E58D8363636
PAIRS = tuple(CLOCK >> (2*j) & 3 for j in range(126))


def certificate(context, b):
    if context not in CONTEXT or b not in (0, 1):
        raise ValueError("expected a receiver context and one decision bit")
    x = FACE | (context << 191) | (b << 201)
    z, width, path = _certificate(x, 202, PAIRS)
    phase = 4 if b else 12
    shell = words()[0][phase]
    if width < len(shell) or word(z % (1 << len(shell)), len(shell)) != shell:
        raise AssertionError("unexpected receiver output")
    return path


def live(v):
    """Inspect the exact 202 cells that reach the socket on the ordinary orbit."""
    z = evolve(certificates()[0] | (stamp(v) << 1894), 1282)
    if z % (1 << 191) != FACE or z >> 191 & 1023 not in CONTEXT:
        raise AssertionError("missing receiver")
    return z >> 191 & 1023, z >> 201 & 1


def targets(t, b, count):
    phase = 4 if b else 12
    yield t+126, 170, words()[0][phase]
    i = ARRIVE[phase]
    for k in range(count):
        u = t+569+k*PERIOD
        yield u, 0, word(PHASES[i], WIDTHS[i])
        bits = "011100"+str(b)+"1"*10
        for j, bit in zip((*range(7), *PROBES), bits, strict=True):
            yield u+2109+j, -884, bit
        i = station(TURN, i)


def verify(row, windows, backend, change=None):
    name, seen = sample(row, [(t, x, len(w)) for t, x, w in windows], backend, flip=change)
    for (t, x, bits), got in zip(windows, seen, strict=True):
        if bits != got:
            raise AssertionError((t, x, bits, got))
    return name


@lru_cache(maxsize=2)
def west(count, backend):
    y = ""
    for _ in range(count):
        y = bridge(TURN, 0, y, backend=backend).data[:-WIDTHS[0]]
    return preload(leave(y, backend), 126, PAIRS, backend)+word(FACE, 191)


def receive(context, b, count=4, *, right="10101", backend="auto"):
    certificate(context, b)
    y = west(count, backend)
    row = Row(y+word(context, 10)+str(b), 235-len(y), right=right)
    return verify(row, [(0, 245, str(b)), *targets(0, b, count)], backend)


def replay(v, toggle=False, count=4, *, right="110010", backend="auto"):
    """Only toggle=True edits a cell. Sampling at tick 1282 precedes the change."""
    z = prefix(count, backend)
    row = Row(z+word(stamp(v), 952), 656-len(z), right=right)
    context, b = live(v)
    if b != capture(v)[0]:
        raise AssertionError("early sample and pin disagree")
    expect = b ^ int(toggle)
    windows = [(1282, 235, word(context, 10)+str(b)), *targets(1282, expect, count)]
    return verify(row, windows, backend, PIN if toggle else None), expect


if __name__ == "__main__":
    for v in range(64):
        print(word(v, 6), live(v), replay(v), replay(v, True))
