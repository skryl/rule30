"""Queue exhaustion with an initially missed packet, then a catch.

The installation accepts literal 010 or 011. The ordinary run reads
no source state to route the clock signal. Edits are diagnostics only.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_resend_train.compass_queue_flare_resend_train import tap
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.quick_stop.binary.quick_stop_binary import age
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("10", "0"))
PROBES = {"writer": (3, 25), "pending": (21, 40), "reread": (33, 52), "empty": (57, 74)}


def fuel(word):
    if word not in ("010", "011"):
        raise ValueError("use 010 or 011")
    return 0x4412478 | int(word[2]) << 20


def install(n, word):
    return Row(f"{fuel(word):027b}"[::-1], 9+13*natural(n), LEFT)


def commands(word):
    """External source comparison. No part of this runs in install."""
    fuel(word)
    return tuple((age(k, w)-age(0, word), p, w)
                 for k, (p, w) in enumerate(PROGRAM.states(word, 4)))


@dataclass(frozen=True)
class Reading:
    word: str
    edit: str | None
    taps_before_edits: str
    packets_through_273: tuple
    catch: int | None
    first_00_end: int | None
    first_spatial: int | None
    through: int
    backend: str


def replay(n, word, *, edit=None, backend="auto"):
    x = install(n, word)
    z = fuel(word)
    a = x.start
    if edit is not None and (word != "010" or edit not in PROBES):
        raise ValueError("use writer, pending, reread or empty on 010")
    offsets = tuple(tap(z, j) for j in range(1, 6))
    if (z >> 26 != 1 or evolve(z, 1) >> 26 != 1 or offsets != (23, 22, 20, 19, 17)
            or "".join(str((z >> i) & 1) for i in offsets[:3]) != word):
        raise AssertionError("moving tap geometry")
    end = 2350+26*n
    probes = {key: (t, a+i, 1) for key, (t, i) in PROBES.items()}
    change = None if edit is None else probes[edit][:2]
    queries = list(probes.values())
    for t in range(end+1):
        queries.extend(((t, -2, 5), (t, a-6, 4), (t, a+8, 6)))
    queries.sort()
    name, raw = sample(x, queries, backend, flip=change)
    obs = dict(zip(queries, raw, strict=True))
    bits = "".join(obs[q] for q in probes.values())
    contacts = [obs[t, a+8, 6] for t in range(end+1)]
    packets = [t+1 for t in range(end) if contacts[t] == "111101"]
    if any(contacts[t][1:5] != "0000" for t in packets):
        raise AssertionError("signature transition")
    if word == "011" and packets:
        raise AssertionError("unexpected packet on 011")
    observed = tuple(t for t in packets if t <= 273)
    caught = next((t for t, w in enumerate(contacts)
                   if w[1:3] == "00" and obs[t, a-6, 4][::3] == "00"), None)
    expected = {
        None: ("1000", (227, 273), 273), "writer": ("1011", (194, 260), 295),
        "pending": ("1010", (), 2319), "reread": ("1001", (260,), 570),
        "empty": ("1000", (227,), 570),
    }[edit] if word == "010" else ("1111", (), None)
    if (bits, observed, caught) != expected:
        raise AssertionError(("probes, attempts, catch", bits, observed, caught))
    windows = [obs[t, -2, 5] for t in range(end+1)]
    trace = "".join(w[-1] for w in windows)
    first = first_end(trace, "00")
    spatial = next((t for t, w in enumerate(windows) if w[:4] == "0011"), None)
    if first != first_break(trace) or first != (None if caught is None else caught+30+26*n):
        raise AssertionError(("clock", first))
    if spatial != (None if first is None else first+1):
        raise AssertionError(("spatial", spatial))
    return Reading(word, edit, bits, observed, caught, first, spatial, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for literal in ("010", "011"):
        print("Source", commands(literal))
        print(replay(args.station, literal, backend=args.backend))
    for diagnostic in PROBES:
        print(replay(args.station, "010", edit=diagnostic, backend=args.backend))
