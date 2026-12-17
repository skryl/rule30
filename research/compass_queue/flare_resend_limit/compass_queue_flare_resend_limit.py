"""Reconstruct the two-miss bound and replay two sharp Flare examples."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_port.compass_queue_flare_port import advance, invariant
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_retry.compass_queue_flare_retry import tap
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SEEDS = {"early": 0x21E78, "0": 0x71CC878, "1": 0x75CC878}


def check():
    """All width-23 possibilities, allowing either eastern neighbor per tick."""
    base = invariant()[0]
    words = {z | j << 16 for z in base for j in range(128)}
    counts = []
    for tick in range(31):
        if tick in (9, 20):
            words = {y for y in words if y >> 9 & 3}  # no earlier pulse
        words = advance(words, tick, 23)
        if (tick+1) % 11 == 9:
            counts.append(sum((z >> 9 & 3) == 1 for z in words))
    if not words or counts[-1]:
        raise AssertionError("invalid two-miss certificate")
    return tuple(counts)


def install(n, mode):
    if mode not in SEEDS:
        raise ValueError("use early, 0 or 1")
    return Row(f"{SEEDS[mode]:027b}"[::-1], 9+13*natural(n), LEFT)


@dataclass(frozen=True)
class Reading:
    mode: str
    edit: bool
    contacts: tuple
    catch: int | None
    first_00_end: int | None
    first_spatial: int | None
    through: int
    backend: str


def replay(n, mode, *, edit=False, backend="auto"):
    x = install(n, mode)
    a = x.start
    if edit and mode != "1":
        raise ValueError("only the high input produces a second head")
    end = 2141+26*n
    probe = (98, a+111, 1)
    queries = [probe]
    for i in range(end+1):
        queries.extend(((i, -2, 5), (i, a-6, 17)))
    queries.sort()
    name, raw = sample(x, queries, backend, flip=probe[:2] if edit else None)
    cells = dict(zip(queries, raw, strict=True))
    if mode != "early":
        z = SEEDS[mode]
        if ((evolve(z, 2) ^ z) >> 25 or evolve(z, 1) >> 26 != 1 or
                tap(z, 1) != 22 or (mode == "1" and tap(z, 4) != 13) or
                x[a+22] != int(mode) or cells[probe] != mode):
            raise AssertionError("failed to copy input to the second probe")
    contacts = []
    caught = None
    for t in range(end+1):
        u = cells[t, a-6, 17]
        phase = u[0] == u[3] == "0"
        if phase != (t % 11 == 9):
            raise AssertionError(("bad phase", t))
        if phase and u[-1] == "0":
            contacts.append(t)
            if u[-2] == "0":
                caught = t
                break
    expected = {"early": 31, "0": None, "1": 2110 if edit else 702}[mode]
    expected_contacts = [9] if mode == "0" else [9, 20, expected]
    if caught != expected or contacts != expected_contacts:
        raise AssertionError(("wrong physical contacts", contacts, caught))
    windows = [cells[t, -2, 5] for t in range(end+1)]
    bits = "".join(w[-1] for w in windows)
    pair = first_end(bits, "00")
    alarm = next((t for t, u in enumerate(windows) if u[:4] == "0011"), None)
    if pair != first_break(bits) or pair != (None if caught is None else caught+30+26*n):
        raise AssertionError(("wrong clock break", pair))
    if alarm != (None if pair is None else pair+1):
        raise AssertionError(("wrong spatial alarm", alarm))
    return Reading(mode, edit, tuple(contacts), caught, pair, alarm, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    p.add_argument("--station", type=int, default=0)
    args = p.parse_args()
    print("Possible isolated-low prefixes at rounds 0, 1 and 2", check())
    for case, cut in (("early", False), ("0", False), ("1", False), ("1", True)):
        print(replay(args.station, case, edit=cut, backend=args.backend))
