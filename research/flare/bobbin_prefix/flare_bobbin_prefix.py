"""Two finite prefixes that decide the generic physical alarm too early.

For each prefix, arbitrary target FIFOs can be reached by extending
the input. The clock outcome is fixed before the extension can matter.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.compass_queue.flare_port.compass_queue_flare_port import advance
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import SHIELD, UPPER
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.bobbin.flare_bobbin import install
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.suffix.forward_loom_bobbin_suffix import compile_suffix
from research.general.orbits.orbits import sample


PRESETS = {"11": (41, 0x61FAD99E78, 38), "00000": (50, 0x1B620FAD99E78, 49)}


def closed(z):
    return z & 0x7FFFFF == 0x4B4841 and (z >> 23) & 511 in SHIELD


def check(prefix):
    width, key, stop = PRESETS[prefix]
    states = {key}
    counts = []
    for t in range(stop):
        if not all((z & 1) == int(bit(47+39*t)) for z in states):
            raise AssertionError("western boundary")
        new = 41-t//4 if prefix == "11" else 50-(t+1)//2
        states = {z % (1 << new) for z in advance(states, t, width)}
        width = new
        counts.append(len(states))
        if t+1 == 29 and not all(z % (1 << 22) == UPPER for z in states):
            raise AssertionError("missing upper receiver")
        if t+1 == 38 and not all(z >> 22 & 1 for z in states):
            raise AssertionError("early catch")
    if stop == 38:
        if not all(closed(z) for z in states):
            raise AssertionError("shield")
    elif not all((z >> 22) & 3 == 0 for z in states):
        raise AssertionError("missing catch")
    return max(counts), width, len(states)


@dataclass(frozen=True)
class Reading:
    prefix: str
    target: str
    suffix: str
    sweeps: int
    upper: int | None
    lower: int | None
    first_00_end: int | None
    through: int
    backend: str


def replay(n, prefix, target, *, backend="auto"):
    width, key, _ = PRESETS[prefix]
    extension = compile_suffix(prefix, target)
    s = scan(0, extension.tape)
    for _ in range(extension.sweeps):
        s = send(s.write, s.ones)
    if s != scan(0, target):
        raise AssertionError("source state")
    x = install(n, extension.tape)
    end = 206+26*n
    windows = [(t, j, w) for t in range(end+1) for j, w in ((-2, 5), (x.start-6, 6+width))]
    name, obs = sample(x, windows, backend)
    trace = "".join(w[-1] for w in obs[::2])
    rows = obs[1::2]
    west = [int(w[6:][::-1], 2) for w in rows]
    if west[0] != key or west[29] % (1 << 22) != UPPER:
        raise AssertionError("wrong entrance")
    if prefix == "11" and not closed(west[38]):
        raise AssertionError("shield")

    def pulse(i, start):
        return next((t for t in range(start, end+1)
                     if all(rows[t][i+j] == "0" for j in (0, 3, 15, 16))), None)

    upper, lower = pulse(13, 29), pulse(0, 0)
    report = first_end(trace, "00")
    expected = (49, 75, 105+26*n) if prefix == "00000" else (None,)*3
    if (upper, lower, report) != expected or first_break(trace) != report:
        raise AssertionError(("physical result", upper, lower, report))
    return Reading(prefix, target, extension.suffix, extension.sweeps,
                   upper, lower, report, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for u in PRESETS:
        print("projected windows", u, check(u))
        for v in ("", "001000"):
            print(replay(args.station, u, v, backend=args.backend))
