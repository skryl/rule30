"""A literal input bit crosses into an active stationary one-shot latch.

The machine is the nonerasing eight-rule Latch with payload 01001. Its
special input family lets a fixed literal bit predict eventual entry into
the terminal cycle. No late command is being selected or transported.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import stack
from research.track_chime.beat.track_chime_beat import SLOT, _wait
from research.track_chime.courier.track_chime_courier import approach
from research.track_chime.octet.track_chime_octet_run import START, WAITS, encode, pad, recover
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack
from research.track_chime.octet import track_chime_octet as gate

PAYLOAD = "01001"
SPINS = 146
HEADER = 4023
PIN = 4033


def length(h):
    if h < 0:
        raise ValueError("expected a nonnegative depth")
    return (34 * 4**h + 23)//3


def digits(b, m=0):
    if b not in (0, 1) or m < 0:
        raise ValueError("expected a bit and a nonnegative family index")
    return "10"+str(int(b))+"0"*(length(3*m+7)-3)


def sweep(p, bits):
    """One sweep of the two-phase machine compiled to eight rules."""
    if not p:
        new = bits[::2]
    else:
        new = "".join("0" if i%2 == 0 else PAYLOAD if x == "1" else ""
                      for i, x in enumerate(bits))
    return p ^ (len(bits) % 2), new


def journey(b, m=0):
    """Stop at a singleton or the first repeated state."""
    seen = set()
    p, bits = 0, digits(b, m)
    while (p, bits) not in seen:
        yield p, bits
        if len(bits) == 1:
            return
        seen.add((p, bits))
        p, bits = sweep(p, bits)


@lru_cache(maxsize=4)
def strip(backend="auto"):
    spins, _ = stack(SPINS, backend)
    seed = word(PHASES[5], WIDTHS[5])+approach(spins, backend)
    if len(seed) != HEADER+6 or not seed.endswith("100000"):
        raise AssertionError("transport alignment")
    return seed[:-6]


def east(b, m=0, backend="auto"):
    source = initial(latch(PAYLOAD), pack(digits(b, m))).data
    if not source.startswith("1000000110"+str(int(b))):
        raise AssertionError("literal input")
    return strip(backend)+source


def table():
    permutation = tuple(map(pad, range(16)))
    result = []
    for i in range(16):
        d, s = recover(26, 2, i)
        result.append(permutation.index(encode(2, not d, 0 if i == gate.LOW else s)))
    return tuple(result)


@lru_cache(maxsize=1)
def west(backend="auto"):
    """Two complete returns and enough control for the third alarm."""
    cmd = bridge(table())
    tape = board(cmd, 0, backend=backend).data[:-WIDTHS[0]]
    target = gate.issue(tape[-(2109+LENGTH-SITE):], backend)
    for _ in range(2):
        for k in reversed(WAITS):
            target = _wait(k, target, backend)
        lower = board(cmd, 0, target, backend=backend).data[:-WIDTHS[0]]
        target = gate.issue(lower, backend)
    if len(target) != 2*SLOT+START+LENGTH-SITE:
        raise AssertionError("western support")
    return target


def replay(b, m=0, *, full=False, backend="auto"):
    """Check the 147 intermediate labels and live gate on one raw orbit."""
    data = east(b, m, backend)
    control = west(backend) if full else gate.issue("", backend)
    row = Row(control+data, -len(control))
    expected = {(0, PIN-4, 5): "0110"+str(int(b))}

    def check_label(t, x, i):
        expected[t, x, WIDTHS[i]] = word(PHASES[i], WIDTHS[i])

    for k in range(SPINS+1):
        check_label(482+16*k, 3869-7*k, ((4 if b else 10)+k) % 16)
    expected[gate.ARRIVAL, gate.PORT, 5] = "01010" if b else "01101"
    check_label(gate.PERIOD, 0, gate.LOW if b else gate.HIGH)
    points = list(expected)
    probes = tuple(range(7))+PROBES
    if full:
        for m0 in range(3):
            i = encode(2, bool(m0%2), (0 if b else 3) if m0 else 2)
            check_label(SLOT*m0, 0, i)
        points = list(expected)
        points.extend((m0*SLOT+START+j, SITE, 1) for m0 in range(3) for j in probes)
    points.sort()
    engine, values = sample(row, points, backend)
    actual = dict(zip(points, values, strict=True))
    for point, want in expected.items():
        if actual[point] != want:
            raise AssertionError((point, actual[point], want))
    alarms = tuple(m0*SLOT+START for m0 in range(3 if full else 0)
                   if all(actual[m0*SLOT+START+j, SITE, 1] == pattern()[j] for j in probes))
    if alarms != ((2*SLOT+START,) if full and not b else ()):
        raise AssertionError(("physical alarms", alarms))
    return engine, actual[gate.ARRIVAL, gate.PORT, 5], alarms


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    opt = parser.parse_args()
    for bit in range(2):
        visits = list(journey(bit))
        print("literal digit", bit, "initial length", len(visits[0][1]),
              "final length", len(visits[-1][1]), "distinct states", len(visits), flush=True)
        print(replay(bit, full=opt.full), flush=True)
