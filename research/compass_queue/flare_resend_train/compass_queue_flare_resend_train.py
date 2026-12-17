"""An actual packet train on one orbit of the Binary Queue.

Each packet starts with 111101 at six adjacent cells. Its inner
four cells become 0000 one tick later. Packet times below are
completion times. The first four miss while the fifth is accepted.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_port.compass_queue_flare_port import advance
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def fuel(b):
    if b not in ("0", "1"):
        raise ValueError("use a single input bit")
    return 0x1CF6C78 | int(b) << 21


def install(n, b):
    return Row(f"{fuel(b):025b}"[::-1], 9+13*natural(n), LEFT)


def tap(z, j):
    return (z ^ evolve(z, 1 << j)).bit_length()-1


def phases():
    """Reconstruct all possible six-bit signatures after opening."""
    words = set(range(0x45A, 1 << 15, 2048))
    result = []
    for j in range(9, 20):
        if any((z >> 8 & 63) == 47 for z in words):
            result.append((j+1) % 11)
        words = advance(words, j, 15)
    return tuple(result)


@dataclass(frozen=True)
class Reading:
    literal: str
    edit: str | None
    taps_before_edits: tuple
    packets_through_317: tuple
    catch: int | None
    first_00_end: int | None
    first_spatial: int | None
    through: int
    backend: str


def replay(n, b, *, edit=None, backend="auto"):
    x = install(n, b)
    z = fuel(b)
    a = x.start
    if edit is not None and (b != "1" or edit not in ("early", "late")):
        raise ValueError("use early or late on the high input")
    if (z >> 24 != 1 or (evolve(z, 1) ^ z) >> 24 or tap(z, 1) != 21 or
            (b == "1" and (tap(z, 3), tap(z, 4)) != (18, 17))):
        raise AssertionError("moving tap geometry")
    end = 667+26*n
    probes = ((0, a+21, 1), (27, a+45, 1), (63, a+80, 1))
    change = {"early": probes[1][:2], "late": probes[2][:2]}.get(edit)
    queries = list(probes)
    for t in range(end+1):
        queries.extend(((t, -2, 5), (t, a-6, 4), (t, a+8, 6)))
    queries.sort()
    name, raw = sample(x, queries, backend, flip=change)
    obs = dict(zip(queries, raw, strict=True))
    bits = tuple(obs[q] for q in probes)
    if bits != (b, b, "0" if edit == "early" else b):
        raise AssertionError(("copy chain", bits))
    contacts = [obs[t, a+8, 6] for t in range(end+1)]
    packets = [t+1 for t in range(end) if contacts[t] == "111101"]
    if any(contacts[t][1:5] != "0000" for t in packets):
        raise AssertionError("signature transition")
    if b == "0" and packets:
        raise AssertionError("unexpected packet on the zero run")
    observed = tuple(t for t in packets if t <= 317)
    expected = (84, 128, 216, 238, 317)
    expected = expected[:{"early": 1, "late": 4, None: 5}[edit]] if b == "1" else ()
    if observed != expected:
        raise AssertionError(("packet train", observed))
    caught = next((t for t, w in enumerate(contacts)
                   if w[1:3] == "00" and obs[t, a-6, 4][::3] == "00"), None)
    if caught != ({None: 317, "early": 636, "late": 438}[edit] if b == "1" else None):
        raise AssertionError(("pulse", caught))
    windows = [obs[t, -2, 5] for t in range(end+1)]
    trace = "".join(w[-1] for w in windows)
    first = first_end(trace, "00")
    spatial = next((t for t, w in enumerate(windows) if w[:4] == "0011"), None)
    if first != first_break(trace) or first != (None if caught is None else caught+30+26*n):
        raise AssertionError(("clock", first))
    if spatial != (None if first is None else first+1):
        raise AssertionError(("spatial", spatial))
    return Reading(b, edit, bits, observed, caught, first, spatial, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print("Possible packet completion phases after opening", phases())
    for literal, diagnostic in (("0", None), ("1", None), ("1", "early"), ("1", "late")):
        print(replay(args.station, literal, edit=diagnostic, backend=args.backend))
