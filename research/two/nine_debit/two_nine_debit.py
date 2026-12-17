"""Live nine-state predicates control independent binary subtraction banks."""
from dataclasses import dataclass

from research.double_tape_pent.debit.double_tape_pent_debit import bank, readings
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two.nine.two_nine import PACKETS, WIDTH, read
from research.two.nine_alarm.two_nine_alarm import _install, selector

RECEIVE = (37937,)+(288470,)*5


@dataclass(frozen=True)
class Debit:
    mask: int
    value: int
    width: int
    gap: int = 0

    @property
    def blocks(self):
        return bank(self.value, [(self.width, self.gap)])

    @property
    def duration(self):
        return 364+self.blocks[0].period


def install(program, state, *, backend="auto", right="0"):
    """Install the complete command prefix before appending the live packet."""
    if type(state) is not int or state not in range(9):
        raise ValueError("expected a packet label from 0 through 8")
    tape = ""
    for d in reversed(tuple(program)):
        tape = _install(RECEIVE, tape, backend)
        tape = d.blocks[0].load(tape, backend)
        tape = _install(selector(d.mask), tape, backend)
    return Row(tape+f"{PACKETS[state]:0{WIDTH[state]}b}"[::-1], -len(tape), right=right)


def replay(program, state, *, backend="auto", right="0"):
    """Read physical data, consecutive writes, borrow and the next packet."""
    program = tuple(program)
    row = install(program, state, backend=backend, right=right)
    t, site, result = 0, 0, []
    for d in program:
        start, origin = t+286, site-132
        t += d.duration
        site -= 168
        probes = [(start, origin, 2), (t-78, origin, 2), (t, site, 14)]
        before, after, packet = sample(row, probes, backend)[1]
        if before[1] != "1" or after[1] != "1":
            raise AssertionError("missing guard")
        local = Row(row.data, row.start-origin-2, row.left, row.right)
        (measurement,), _ = readings(local, d.blocks, [start], initial=int(before[0]),
                                     backend=backend)
        result.append((measurement.source, measurement.updated, after == "01",
                       read(packed(packet))))
    return result


if __name__ == "__main__":
    plan = [Debit(1, 0, 4, 7), Debit(4, 13, 6, 1)]
    for s in (0, 1):
        print("input label", s, replay(plan, s))
