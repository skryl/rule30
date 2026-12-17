"""Measure which of two recurring payloads reached the port from site -535."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.port.double_relay_port import PERIOD, SETUP, intervention
from research.double_relay.port_alternate.double_relay_port_alternate import cycle as alternate
from research.double_relay.port_column.double_relay_port_column import observe
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.double_tape_pent.pulse.double_tape_pent_pulse import alarms
from research.general.orbits.orbits import sample


def code(w, v, phase, q):
    """An involution at each possible end. Both branches use the same map."""
    key = 3 if phase == len(v)+1 else 2 if phase == len(w)+len(v)+1 else 0
    return key if q == 0 else 0 if q == key else q


def cycle(w, v):
    """Encode the five table entries once per command, independent of the input."""
    rows = alternate(w, v)
    return tuple(tuple(code(w, v, (i+1) % len(rows), row[code(w, v, i, q)])
                       for q in range(5)) for i, row in enumerate(rows))


@lru_cache(maxsize=3)
def _tape(w, v, count, backend):
    steps = tuple(map(table, cycle(w, v)))
    return tape((table(SETUP),)+tuple(steps[i % len(steps)] for i in range(count)), backend)


def install(w, v, rounds, bit=1, *, backend="auto"):
    _natural(rounds, bit)
    if not rounds or bit > 1:
        raise ValueError("expected positive rounds and a bit")
    count = rounds*(len(w)+len(v)+2)
    return Installation(pent_install(_tape(w, v, count, backend), 4*bit), 10, count)


@dataclass(frozen=True)
class Reading:
    bits: str
    station: tuple
    written: str
    received: str

    @property
    def events(self):
        return list(alarms(self.bits))

    @property
    def heads(self):
        return "".join("10110"[q] for q in self.station)


def replay(w, v, rounds, bit=1, *, edit=None, backend="auto"):
    """Check every tick. Read the selector before a possible edit, then at return."""
    p = len(w)+len(v)+2
    flip = None
    if edit is not None:
        _natural(edit)
        if edit >= rounds:
            raise ValueError("edit is outside the observed rounds")
        flip = intervention(1+p*edit)
    part = install(w, v, rounds, bit, backend=backend)
    bits = observe(part, flip=flip, backend=backend).bits
    flips = () if flip is None else (flip,)
    station = tuple(part.labels(flips=flips, backend=backend))[1:]
    windows = [window for k in range(rounds)
               for window in ((*intervention(1+p*k), 1), ((p*k+1)*PERIOD, 7, 1))]
    _, pins = sample(part.row, windows, backend, flips=flips)
    return Reading(bits, station, "".join(pins[::2]), "".join(pins[1::2]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w", nargs="?", default="00")
    parser.add_argument("v", nargs="?", default="1")
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=1)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    data = replay(args.w, args.v, args.rounds, args.bit, edit=args.edit)
    print("Selector written at -301", data.written, "returned at 7", data.received)
    print("All station heads", data.heads)
    print("End pulses on -535", data.events)
    print("Intervals", [b-a for a, b in zip(data.events, data.events[1:])])
