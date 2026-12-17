"""Feed a stationary clock listener from the auxiliary Toggle/Stack reader."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track.clock.track_clock import Listener, accepted, detect, schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode, table
from research.track.singleton.track_singleton import body
from research.track.stack.track_stack import Receiver
from research.track.stripe.track_stripe import install, locate
from research.track.toggle.track_toggle import Row


class Relay:
    """Six delayed bits per site. Bit d is the site d steps west of zero."""

    def __init__(self):
        self.rows = deque([0]*6)

    def tick(self, source=0):
        new = source | (self.rows.popleft() >> 1)
        self.rows.append(new)
        return bool(new & 1)


class Run(NamedTuple):
    backend: str
    openings: list
    arrivals: list
    alarms: list


def replay(tape, rules, until, backend="auto"):
    if until < 0:
        raise ValueError("negative horizon")
    initial = install(tape)
    width = -locate(initial)
    engine, data = sample(initial, ((g, -width-1, 4) for g in range(until+1)), backend)
    row, receiver = Row.seed(initial.data), Receiver(rules)
    line, listener = Relay(), Listener()
    openings, arrivals, alarms = [], [], []
    pending = deque()
    for g in range(until+1):
        assert (row.raw >> g) & 15 == int(data[g][::-1], 2)
        arm = bool(row.outlet & row.pulse)
        incoming = receiver.tick(row.packet(), arm)
        source = 0
        for name, k, _ in incoming:
            if name == "done" or (name == "head" and k == 0):
                # A single strobe, including on entry to an empty stage.
                assert not source and k == len(openings)
                d = width+k
                openings.append((g, -d))
                source = 1 << d
                pending.append(g+6*d)
        listener.wait()
        pulse = line.tick(source)
        assert pulse == bool(pending and pending[0] == g)
        if pulse:
            pending.popleft()
            arrivals.append(g)
            if listener.pulse():
                alarms.append(g)
        if g != until:
            row = row.step()
    return Run(engine, openings, arrivals, alarms)


def symbolic(program, word, commands):
    """Compute exact arrival dates without evolving the gigantic stripe."""
    tape = encode(word)
    if not tape:
        raise ValueError("nonempty tape required")
    width = body(tape)
    previous = None
    for k, (state, reference) in enumerate(zip(program.states(tape, commands),
                                                schedule(program, word, commands), strict=True)):
        _, queue = state
        age = (1+body(queue)) << (3*k)
        date = 2*age+7*k+6*width+1
        if previous is not None:
            t, other = previous
            assert date > t and accepted(date-t) == accepted(reference.read-other)
        yield date
        previous = date, reference.read


def alarms(program, word, commands=256):
    dates = list(symbolic(program, word, commands))
    return len(dates), [i+1 for i in detect(dates)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
    for name, program in (("Track", Program(table("00100"))), ("Latch", latch("010"))):
        for word in ("00000", "00100"):
            print("symbolic", name, word, alarms(program, word, 360))
