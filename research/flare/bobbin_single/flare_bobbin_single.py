"""A site-2 alarm and two veto experiments on the generic Bobbin installation.

Only load("0") and load("1") have this guarantee. Rule 30 runs unaided.
Sampling the moving cells is diagnostic and never gates the stationary detector.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.bobbin.flare_bobbin import install, tap
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw, scan
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Reading:
    bit: str
    edit: str | None
    probes: str
    completions_through_1292: tuple
    upper: int | None
    lower: int | None
    first_00_end: int | None
    spatial: int | None
    through: int
    backend: str


def replay(n, bit, *, edit=None, backend="auto"):
    if bit not in ("0", "1"):
        raise ValueError("one input bit")
    if edit is not None and (bit != "0" or edit not in ("generated", "empty")):
        raise ValueError("edits use generated or empty on X0")
    x = install(n, load(bit))
    a = x.start
    if (tap(x, 4), tap(x, 7)) != (a+32, a+26):
        raise AssertionError("tap coordinates")
    probes = {"input": (0, a+32, 1), "generated": (129, a+155, 1),
              "empty": (265, a+291, 1)}
    change = None if edit is None else probes[edit][:2]
    end = 1646+26*n
    windows = list(probes.values())
    for t in range(end+1):
        windows.extend(((t, -2, 5), (t, a-6, 33)))
    windows.sort()
    name, raw_bits = sample(x, windows, backend, flip=change)
    obs = dict(zip(windows, raw_bits, strict=True))
    bits = "".join(obs[q] for q in probes.values())
    stations = [obs[t, a-6, 33] for t in range(end+1)]
    contacts = [w[27:33] for w in stations]
    packets = tuple(t+1 for t in range(29, end) if contacts[t] == "111101")
    if any(contacts[t][1:5] != "0000" for t in packets):
        raise AssertionError("incomplete packet")
    if bit == "1" and packets:
        raise AssertionError("packet on the shielded input")
    early = tuple(t for t in packets if t <= 1292)

    def pulse(i, start):
        return next((t for t in range(start, end+1)
                     if all(stations[t][i+j] == "0" for j in (0, 3, 15, 16))), None)

    upper = pulse(13, 29)
    lower = pulse(0, 0)
    west = [obs[t, -2, 5] for t in range(end+1)]
    trace = "".join(w[-1] for w in west)
    first = first_end(trace, "00")
    spatial = next((t for t, v in enumerate(west) if v[:4] == "0011"), None)
    if first != first_break(trace):
        raise AssertionError("heartbeat")
    if (lower, first, spatial) != ((None,)*3 if upper is None else
                                  (upper+26, upper+56+26*n, upper+57+26*n)):
        raise AssertionError(("flight", upper, lower, first, spatial))
    return Reading(bit, edit, bits, early, upper, lower, first, spatial, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for b in ("0", "1"):
        print("input", load(b))
        for t, w in enumerate(raw(load(b), 12)):
            print(t, w, scan(t, w))
        print(replay(args.station, b, backend=args.backend))
    for diagnostic in ("generated", "empty"):
        print(replay(args.station, "0", edit=diagnostic, backend=args.backend))
