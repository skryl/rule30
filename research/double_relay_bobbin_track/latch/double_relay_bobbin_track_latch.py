"""A 40-command latch with the same eight rules on both input branches.

The full replay uses ordinary CTS commands. The short physical replay
evolves a moving Rule 30 band, using exact tap periods to reduce ages.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import Machine, encode
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import walk


def latch(payload):
    binary(payload)

    def write(p, q, b):
        if not p:
            return "" if q else str(b)
        return "0" if q else payload if b else ""

    return Machine(lambda p, b: 1, write)


@dataclass(frozen=True)
class Trace:
    bits: str
    phase: int
    tape: str

    def alarms(self, keep=lambda j: True):
        """Command of the third high. A lost report counts as low."""
        return tuple(signals(b if keep(j) else "0" for j, b in enumerate(self.bits)))


def replay(payload, word, commands):
    """Execute the raw eight-phase source, with no generation resets."""
    if not word:
        raise ValueError("the latch requires a nonempty input")
    states = latch(payload).program.states(encode(word), commands)
    bits = []
    for j, (phase, tape) in enumerate(states):
        if not tape:
            raise AssertionError(("empty tape", j))
        if j < commands:
            bits.append(tape[0])
    return Trace("".join(bits), phase, tape)


def _number(tape):
    return int(tape[::-1] or "0", 2)


@lru_cache(maxsize=24)
def _calibration(rank):
    # The adjacent pair after 2**rank ticks in the right-moving frame.
    if rank == 0:
        return walk(3, 1)
    return walk(_calibration(rank-1), 1 << (rank-1))


@lru_cache(maxsize=64)
def _row(age):
    return walk(3, age)


@dataclass(frozen=True)
class Contact:
    command: int
    tick: int
    site: int
    bit: str


def contacts(payload, word, count=21, *, loss=lambda k: 0):
    """Read the first taps from a single Quiet board, with finite retries.

    The initial patch may be very large. For a tap of rank k+1, evolving
    the adjacent pair for (initial age + tick) mod 2**(k+2) suffices.
    No CTS state or predicted output is used to schedule the next tap.
    """
    if not word or not 0 <= count <= 21:
        raise ValueError("expected a nonempty word and at most 21 reads")
    rules = latch(payload).program.rules
    encoded = encode(word)
    initial = 3 + 2*_number(encoded)
    extent, elapsed, missed = len(encoded), 0, 0
    for k in range(count):
        attempts = loss(k)
        if attempts < 0:
            raise ValueError("negative retry count")
        missed += attempts
        tick = elapsed + (1 << k) + (missed << (k+2))
        delta = _calibration(k+1) ^ 3
        if not delta:
            raise ArithmeticError("tap outside the simulated band")
        distance = (delta & -delta).bit_length()-1
        row = _row((initial+tick) % (1 << (k+2)))
        high = (row >> distance) & 1
        yield Contact(k, tick, tick-distance, str(high))
        written = rules[k % 8] if high else ""
        elapsed += ((1 if high else 3) << k) + (_number(written) << (extent+1))
        extent += len(written)


def main():
    for word in ("00000", "00100"):
        trace = replay("010", word, 400)
        print(word, "reports", trace.alarms())
        print(word, "after missing commands 0 to 279", trace.alarms(lambda i: i >= 280))
        if word == "00000":
            print("commands 200 to 239", trace.bits[200:240])
            print("commands 240 to 279", trace.bits[240:280])
    data = tuple(contacts("010", "0", loss=lambda k: k % 3))
    samples = "".join(r.bit for r in data)
    if samples != replay("010", "0", len(data)).bits:
        raise AssertionError("tap and raw source disagree")
    print("Rule 30 from singleton", samples)
    print("high contacts", [(r.command, r.tick, r.site) for r in data if r.bit == "1"])


if __name__ == "__main__":
    main()
