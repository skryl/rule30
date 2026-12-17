"""Replay a missed input and a caught generated copy on a Flare receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_port.compass_queue_flare_port import advance
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_retry.compass_queue_flare_retry import tap
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("1",))


def fuel(b):
    if b not in ("0", "1"):
        raise ValueError("use one literal bit")
    return 0x1CE1C78 | int(b) << 20


def install(n, b):
    return Row(f"{fuel(b):025b}"[::-1], 9+13*natural(n), LEFT)


def opening():
    """All allowed width-12 prefixes on the next eleven ticks."""
    phases = [{0x45A, 0xC5A}]
    for j in range(11):
        phases.append(advance(phases[-1], 9+j, 12))
    return phases


@dataclass(frozen=True)
class Reading:
    literal: str
    child: str
    changed: bool
    arrivals: tuple
    caught: int | None
    first_pair_end: int | None
    first_spatial: int | None
    through: int
    backend: str


def replay(n, b, *, edit=False, backend="auto"):
    x = install(n, b)
    a = x.start
    z = fuel(b)
    if edit and b != "1":
        raise ValueError("the zero run does not produce another head")
    if ((evolve(z, 2) ^ z) >> 23 or evolve(z, 1) >> 24 != 1 or
            tap(z, 1) != 20 or (b == "1" and tap(z, 4) != 15)):
        raise AssertionError("moving program or tap misplaced")
    end = 882+26*n
    probe = (98, a+113, 1)
    queries = [probe]
    for i in range(end+1):
        queries.extend(((i, -2, 5), (i, a-6, 17)))
    queries.sort()
    flip = probe[:2] if edit else None
    name, raw = sample(x, queries, backend, flip=flip)
    cells = dict(zip(queries, raw, strict=True))
    if x[a+20] != int(b) or cells[probe] != b:
        raise AssertionError("literal was not copied to the second tap")
    contacts = []
    accepted = None
    for i in range(end+1):
        u = cells[i, a-6, 17]
        if i % 11 == 0 and u[6:15] != "000111100":
            raise AssertionError(("lost rest", i))
        phase = u[0] == u[3] == "0"
        if phase != (i % 11 == 9):
            raise AssertionError(("bad phase", i))
        if phase and u[-1] == "0":
            contacts.append(i)
            if u[-2] == "0":
                accepted = i
                break
    low = [cells[i, -2, 5] for i in range(end+1)]
    bits = "".join(u[-1] for u in low)
    pair = first_end(bits, "00")
    spatial = next((i for i, u in enumerate(low) if u[:4] == "0011"), None)
    expect = (537 if edit else 504) if b == "1" else None
    if accepted != expect or contacts != ([] if expect is None else [20, expect]):
        raise AssertionError((contacts, accepted))
    if pair != first_break(bits) or pair != (None if expect is None else expect+30+26*n):
        raise AssertionError(("heartbeat", pair))
    if spatial != (None if pair is None else pair+1):
        raise AssertionError(("spatial", spatial))
    return Reading(b, cells[probe], edit, tuple(contacts), accepted, pair, spatial, end, name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for literal, diagnostic in (("0", False), ("1", False), ("1", True)):
        print(replay(args.station, literal, edit=diagnostic, backend=args.backend))
