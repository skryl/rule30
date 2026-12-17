"""Two vertical clock-loss probes on one unedited eight-rule orbit.

Use a compact binary Quiet schedule for practical replay. The universal
Lean theorem uses the larger padded ternary-slot schedule. Both use the
same Flare guard, six-bit vertical test and complementary time shift.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.flare.first.flare_first import bit, packed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ALLOWED = 0x2850228044088000
WINDOW = 128


def board(first):
    """Compact fixed-length X0 / X1 data immediately east of the guard."""
    if first not in (0, 1):
        raise ValueError("expected X0 or X1")
    left = "".join(str(bit(17-i)) for i in range(143))
    tape = "0"*first+"1"+"0"*(7-first)
    return Row(packed(176, 8)+"10"+tape, 0, left), tape


def loss(bits):
    """First invalid six-sample window, counted by its ending tick."""
    word = 0
    for k, b in enumerate(bits):
        word = (word >> 1) | (int(b) << 5)
        if k >= 5 and not (ALLOWED >> word) & 1:
            return k
    return len(bits)


@dataclass(frozen=True)
class Reading:
    command: int
    start: int
    partner: int
    first: int
    second: int
    backend: str

    @property
    def high(self):
        return self.first < self.second


def probes(row, i, t, q, backend="auto", flip=None):
    """All windows are ordinary cells. No time or position reduction."""
    other = t+35*q
    windows = [(a+u, a-1, 1) for a in (t, other) for u in range(WINDOW)]
    name, cells = sample(row, windows, backend, flip=flip)
    first = loss(cells[:WINDOW])
    second = loss(cells[WINDOW:])
    if first == second:
        raise ArithmeticError("no unique first break in observation budget")
    return Reading(i, t, other, first, second, name), cells


def replay(first, count=11, backend="auto"):
    """The observer advances only from the measured bit and the rules."""
    if not 1 <= count <= 11:
        raise ValueError("compact replay covers 1 through 11 heads")
    row, tape = board(first)
    rules = track("1").program.rules
    elapsed = age(0, tape)
    extent = len(tape)
    records = []
    for i in range(count):
        q = 128 << (i+1)
        t = 128*(elapsed+(1 << i))+40*q
        if records and records[-1].partner+WINDOW > t:
            raise AssertionError("overlapping probes")
        reading, cells = probes(row, i, t, q, backend)
        records.append(reading)
        out = rules[i % 8] if reading.high else ""
        elapsed += ((1 if reading.high else 3) << i)+(number(out) << (extent+1))
        extent += len(out)

    # Independent source check after the entire physical replay.
    for i, reading in enumerate(records):
        if not tape or (tape[0] == "1") != reading.high:
            raise AssertionError(("wrong measured head", i))
        tape = tape[1:]+(rules[i % 8] if tape[0] == "1" else "")

    # A separate diagnostic run. Infer the emitted coordinate *after*
    # observing the two waiting times. It is absent from the observer.
    lag = min(reading.first, reading.second)
    changed, edited = probes(row, i, t, q, backend, (t, t-1-lag))
    for begin in (0, WINDOW):
        stop = begin+lag
        if cells[begin:stop] != edited[begin:stop] or cells[stop] == edited[stop]:
            raise AssertionError("wrong first change")
    if changed.high == reading.high or min(changed.first, changed.second) != lag:
        raise AssertionError("veto did not reverse the comparison")
    return records, changed


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=11)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for first in range(2):
        records, changed = replay(first, args.count, args.backend)
        print(f"X{first}", records[0].backend, "".join(str(int(r.high)) for r in records))
        for r in records:
            print(r.command, r.start, r.partner, r.first, r.second)
        print("diagnostic", changed.first, changed.second)
