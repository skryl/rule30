"""A closed cyclic tag family on the stationary five-state Rule 30 port."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import LABEL, install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Program
from research.two_feedback.five.two_feedback_five import PACKETS

SOURCE = Program(("11", "01", ""))
WORDS = ("", "1", "01", "101", "11")
STATES = ((0, 1, 2), (0, 1, 2, 4), (0, 1, 2, 3))
ACTION = ((0, 4, 1, 0, 0), (0, 2, 1, 0, 3), (0, 0, 1, 2, 1))
SETUP = (1, 2, 2, 2, 2)
PACKET = (26, 50, 178, 238, 78)
PERIOD = 6566
WRITE = 663


def program(count, phase=0):
    """Repeat the same three ten-command instructions independently of data."""
    _natural(count, phase)
    if phase >= 3:
        raise ValueError("expected a rotation from 0 through 2")
    steps = tuple(map(table, ACTION))
    return tuple(steps[(phase+i) % 3] for i in range(count))


@lru_cache(maxsize=4)
def _tape(count, phase, startup, backend):
    # One further pass supplies the western edge of the last observed cone.
    steps = program(count+1-int(startup), phase)
    if startup:
        steps = (table(SETUP),)+steps
    return tape(steps, backend)


def install(count, state=1, phase=0, *, backend="auto"):
    """An exact finite prefix of the infinite stationary experiment."""
    _natural(count, state, phase)
    if phase >= 3 or state not in STATES[phase]:
        raise ValueError("unsupported queue and phase")
    row = pent_install(_tape(count, phase, False, backend), state)
    return Installation(row, 10, count)


def launch(count, bit=0, phase=0, *, backend="auto"):
    """Include a first physical pass reading a single input bit at −2."""
    _natural(count, bit)
    if not count or bit > 1:
        raise ValueError("expected at least one pass and one bit")
    row = pent_install(_tape(count, phase, True, backend), 4*bit)
    return Installation(row, 10, count)


def intervention(number):
    """Flip one already written packet bit, counting the first pass as 1."""
    _natural(number)
    if not number:
        raise ValueError("pass numbers start at one")
    return (number-1)*PERIOD+WRITE, -301


@dataclass(frozen=True)
class Trace:
    station: tuple[int, ...]
    entered: tuple[int, ...]
    written: tuple[int, ...]
    pin: tuple[int, ...]
    events: tuple[tuple[int, int], ...]

    def hits(self, word):
        code = WORDS.index(word)
        return tuple(t for t, q in self.events if q == code)

    @property
    def words(self):
        return tuple(WORDS[q] for _, q in self.events)


def observe(part, edit=None, *, backend="auto"):
    """Read the packet before an optional edit and scan Flash at every tick."""
    flips = () if edit is None else (intervention(edit),)
    if edit is not None:
        if edit > part.count:
            raise ValueError("edit outside the experiment")
        check = sample(part.row, [(flips[0][0], -308, 8)], backend)[1][0]
        if packed(check) not in PACKET[1:3]:
            raise ValueError("the selected packet must be 1 or 01")
    station = tuple(part.labels(flips=flips, backend=backend))
    windows = [(i*PERIOD+t, j, w) for i in range(part.count)
               for t, j, w in ((533, -248, 8), (WRITE, -308, 8), (PERIOD, 7, 1))]
    raw = tuple(map(packed, sample(part.row, windows, backend, flips=flips)[1])) if windows else ()
    events = tuple(part.events(through=part.end, flips=flips))
    return Trace(station, raw[::3], raw[1::3], raw[2::3], events)


def replay(count, state=1, phase=0, *, bit=None, edit=None, backend="auto"):
    """Check local source steps against measurements after the physical run.

    count includes the optional single-bit initialization pass. edit selects
    one 1 ↔ 01 substitution, indexed by the physical pass that wrote it.
    """
    if bit is None:
        part = install(count, state, phase, backend=backend)
    else:
        part = launch(count, bit, phase, backend=backend)
    obs = observe(part, edit, backend=backend)
    if obs.station[0] != (state if bit is None else 4*bit):
        raise AssertionError("wrong opening state")
    if obs.events != tuple((PERIOD*i+1118, q) for i, q in enumerate(obs.station[1:])):
        raise AssertionError("unexpected all-tick event")
    for i, q in enumerate(obs.station[:-1]):
        if obs.entered[i] != PACKETS[LABEL[q]]:
            raise AssertionError("wrong released packet")
        if i == 0 and bit is not None:
            expected = 1+bit
        else:
            p = (phase+i-int(bit is not None)) % 3
            if q not in STATES[p]:
                raise AssertionError("queue left the closed domain")
            _, w = list(SOURCE.states(WORDS[q], 1, p))[-1]
            expected = WORDS.index(w)
        if obs.written[i] != PACKET[expected]:
            raise AssertionError("wrong newly written packet")
        if i+1 == edit:
            expected = PACKET.index(obs.written[i] ^ 128)
        if obs.station[i+1] != expected:
            raise AssertionError("wrong packet at the receiving station")
        if expected in (1, 2) and obs.pin[i] != expected-1:
            raise AssertionError("wrong bit at site 7")
    return obs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=11)
    parser.add_argument("--phase", type=int, choices=range(3), default=0)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--state", type=int, choices=range(5), default=1)
    group.add_argument("--bit", type=int, choices=range(2))
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    trace = replay(args.count, args.state, args.phase, bit=args.bit, edit=args.edit)
    print("Station labels", trace.station)
    print("Packets before any edit", trace.written)
    print("Return pin at site 7", trace.pin)
    print("Flash at −4904", tuple((t, WORDS[q] or "ε") for t, q in trace.events))
