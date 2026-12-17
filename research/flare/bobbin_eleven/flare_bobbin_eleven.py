"""Eleven physical packets on the two-bank Bobbin X0 installation.

No edit is required to observe the stationary alarm. The optional edits
test causal sensitivity to the generated and terminal moving cells.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import neutral
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.bobbin.flare_bobbin import tap
from research.flare.bobbin_two.flare_bobbin_two import install
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Reading:
    tape: str
    edit: str | None
    moving_probes: str
    packets_through_1292: tuple
    first_open: int | None
    upper: int | None
    first_00_end: int | None
    spatial: int | None
    through: int
    backend: str


def replay(n, bit, *, edit=None, backend="auto"):
    if bit not in ("0", "1"):
        raise ValueError("one record bit")
    if edit is not None and (bit != "0" or edit not in ("generated", "empty")):
        raise ValueError("the two diagnostic edits are defined on X0")
    tape = load(bit)
    x = install(n, tape)
    a = x.start
    d = tap(x, 7)
    if d != a+50:
        raise AssertionError("moving tap")
    probes = {"generated": (129, d+129, 1), "empty": (265, d+265, 1)}
    flip = probes[edit][:2] if edit else None
    end = 1536+26*n
    windows = list(probes.values())
    windows.extend((t, p, k) for t in range(end+1) for p, k in ((-2, 5), (a-6, 33)))
    windows.sort()
    name, bits = sample(x, windows, backend, flip=flip)
    obs = dict(zip(windows, bits, strict=True))
    readings = "".join(obs[q] for q in probes.values())
    station = [obs[t, a-6, 33] for t in range(end+1)]
    if any(not neutral(int(station[t][6:25][::-1], 2)) for t in range(9, 76, 11)):
        raise AssertionError("lower gate")
    packets = tuple(t+1 for t in range(29, 1292) if station[t][27:] == "111101")
    if any(station[t][28:32] != "0000" for t in packets):
        raise AssertionError("incomplete packet")
    opened = next((t for t in range(38, end+1, 11) if station[t][28] == "0"), None)
    upper = next((t for t in range(29, end+1)
                  if all(station[t][j] == "0" for j in (13, 16, 28, 29))), None)
    lower = next((t for t in range(end+1)
                  if all(station[t][j] == "0" for j in (0, 3, 15, 16))), None)
    west = [obs[t, -2, 5] for t in range(end+1)]
    trace = "".join(w[4] for w in west)
    first = first_end(trace, "00")
    spatial = next((t for t, w in enumerate(west) if w[:4] == "0011"), None)
    if first != first_break(trace):
        raise AssertionError("clock")
    if (lower, first, spatial) != ((None,)*3 if upper is None else
                                  (upper+26, upper+56+26*n, upper+57+26*n)):
        raise AssertionError(("flight", upper, lower, first, spatial))
    return Reading(tape, edit, readings, packets, opened, upper, first, spatial, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for b, change in (("0", None), ("1", None), ("0", "generated"), ("0", "empty")):
        print(replay(args.station, b, edit=change, backend=args.backend))
