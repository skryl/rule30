"""Literal Latch commands, selected-launch ages and the active-high plate."""
from research.coupler.overview.coupler import STOCK
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET

PLATE = 0x300F8F82


def command(n):
    return 40*(n+1)+10


def tape(n, enabled):
    return "10000000"+("" if enabled else "1"+"0"*(command(n)-9))


def age(j, w):
    return (2*((1 << len(w))-1 + int(w[::-1] or "0", 2))+5) << j


def source(payload, n, enabled, extra=200):
    program = latch(payload).program
    k = command(n)
    v = tape(n, enabled)
    states = list(program.states(v, k+extra))
    heads = "".join(w[0] for _, w in states)
    return tuple(signals(heads)), states


def strobe(n):
    return (2053 << command(n))-517


def relay(links, bit, tail="0", backend="auto"):
    """Direct ordinary simulation from the contact row."""
    row = Row(f"{PLATE | bit << 31:032b}"[::-1], 41*links+1, wall(3), tail)
    target = 73 + 129*links
    probes = [(0, 0, 17), (1, 41*links+1, 31)] + [(t, 0, 17) for t in range(1, target+20)]
    mode, values = sample(row, probes, backend)
    if int(values[1][::-1], 2) != STOCK | ((1-bit) << 30):
        raise AssertionError("incorrect polarity")
    rows = values[:1] + values[2:]
    hit = next((i for i, r in enumerate(rows) if r.startswith("01")), None)
    if hit is not None and int(rows[hit][1:][::-1], 2) != PACKET:
        raise AssertionError("packet")
    if hit != (target if bit else None):
        raise AssertionError((links, bit, hit))
    return mode, hit


if __name__ == "__main__":
    for b in (0, 1):
        events, _ = source("010", 2, b)
        print("enabled", b, "third highs", events, "first report after contact", relay(5, b))
