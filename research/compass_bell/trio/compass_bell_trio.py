"""Read a complete Bell command status at one site for three ticks.

The column stays fixed for each reading. Command boundaries still
come from the Bell observer. Every gate phase recurs off schedule.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.overview.compass_bell import Target, encode_program, launch, replay
from research.compass_bell.duet.compass_bell_duet import delay
from research.compass.ring.compass_ring import verify
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import BASE, P


# The first bit is the physical NOR output.
STATUS = {"000": (None, False), "001": ("0", False), "011": ("1", False),
          "010": ("0", True), "100": ("1", True)}


def decode(triple):
    if triple not in STATUS:
        raise ValueError("Not a Bell instruction status")
    return STATUS[triple]


def wait(slot, lag):
    """Alignment from a delayed opening with lag west steps already made."""
    return (delay(slot)-lag) % 26


def windows(t):
    """The fourth bit only screens out the accidental residue 2."""
    return [(t+k, t+10, 1) for k in range(1, 5)]


@lru_cache(maxsize=8)
def phases(backend="auto"):
    requests = [site for i in range(13) for site in windows(P*i+1)]
    _, bits = sample(BASE, requests, backend)
    return tuple("".join(bits[i:i+4]) for i in range(0, len(bits), 4))


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    triple: str
    fourth: str

    @property
    def marked(self):
        return self.triple[0] == "1"

def observe(p, word, steps=3, *, packed=False, full=False, backend="auto"):
    """Use Bell's qualified starts. Optionally check the original trajectory."""
    device, launches = replay(p, word, steps, packed=packed, full=full, backend=backend)
    origin = launch(p, encode_program(p) if packed else 0, 0, word)
    initial_age = P*origin+1
    columns = phases(backend)
    seen = {}
    rows = []
    for step in launches:
        t = step.start
        data = columns[(origin+t//P) % 13]
        event = Reading(t+1, t+10, data[:3], data[3])
        if decode(event.triple) != (step.head, step.head is not None and p.armed(step.phase)):
            raise AssertionError(("status", event, step))
        if step.pulse != event.marked or (data == "1001") != step.pulse:
            raise AssertionError(("gate", event, step))
        rows.append(event)
        for (tick, site, width), bit in zip(windows(initial_age+t), data, strict=True):
            seen[tick, site-tick, width] = bit
    if full:
        device = verify(BASE, seen, 32, backend)
    return device, rows


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rules", default="1,,,")
    cli.add_argument("--mark", type=int, default=1)
    cli.add_argument("--word", default="1")
    cli.add_argument("--steps", type=int, default=3)
    cli.add_argument("--packed", action="store_true")
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                     default="auto")
    args = cli.parse_args()
    table = Target(Program(tuple(args.rules.split(","))), args.mark)
    print("Strobe phases", phases(args.backend))
    name, log = observe(table, args.word, args.steps, full=args.full, packed=args.packed,
                        backend=args.backend)
    for row in log:
        print(row, decode(row.triple))
    print(name, "full replay" if args.full else "period reduction")
