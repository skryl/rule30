#!/usr/bin/env python3
"""A self-timed two-counter result drives a recurring pair of raw registers."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _batch, _bits, _dense, _drive
from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import digits, word
from research.double_tape.infinite.double_tape_infinite import infinite, key
from research.double_tape.wave.double_tape_wave import MODE, first
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_reach.overview.two_reach_latch import Instruction, State, script

PIVOTS = (275, 288)
WIDTH = 305
MASK = (1 << WIDTH)-1
PACKET = (
    (0x13018be93f053b99ab84f04f43c0abdb4e6797c0f1c7e43b9837a6bea65d6c416fd3a57075722,
     0x839119bbf053b99ab84f04f43c0abdb4e6797c0f1c7e43b9837a6bea65d6c416fd3a57075722),
    (0xa5e61301534c888c1a8fe7694ca5f1a51e7ce22c7363ff612a681341140c0817fa1b25f305ff,
     0x1b93b1301534c888c1a8fe7694ca5f1a51e7ce22c7363ff612a681341140c0817fa1b25f305ff),
)


def _step(z):
    return evolve(word(0) | (z << 16), 8) & MASK


def _bit(z, i):
    return (z >> i) & 1


def seams():
    """Rebuild the 31 chains of eight forced predecessors."""
    phases = [evolve(key(), t+1) for t in range(8)]
    locations = []
    for r in range(31):
        start = 4051-4064*r//31
        d = 0
        for phase in phases:
            for pos in range(d, 113):
                i = (start+pos) % 4064
                if i <= 4045 and (phase >> i) & 7 == 2:
                    break
            else:
                raise AssertionError("no synchronization peak")
            locations.append(pos)
            d = pos+3
    return bytes(locations)


def certificates():
    """Check growth, phase, all independent controls and carry interventions."""
    for q, pivot in enumerate(PIVOTS):
        for p, z in enumerate(PACKET[q]):
            assert _bit(z, 0) == q and _bit(z, pivot) == p
            assert z & ((1 << pivot)-1) == PACKET[q][0] & ((1 << pivot)-1)
            assert _step(z) == PACKET[q][1-p]
            for i in range(1, WIDTH):
                if i != pivot:
                    for b in (0, 1):
                        x = (z & ((1 << i)-1)) | b << i
                        assert _bit(_step(_step(x)), i) == _bit(z, i)
            lamp = evolve(z, 7)
            a, b = (1-q) & p, q & p
            assert (_bit(lamp, 261), 1-_bit(lamp, 274)) == (a, b)
            assert _bit(lamp, 247) == _bit(lamp, 262) == 1-q
            for u in (0, 1):
                for v in (0, 1):
                    x = lamp ^ (((1-q) ^ u) << 247) ^ ((q ^ v) << 262)
                    s, c = evolve(x, 8), evolve(x, 19)
                    assert (_bit(s, 245), 1-_bit(s, 258)) == (a ^ u, b ^ v)
                    assert (_bit(c, 223), 1-_bit(c, 252)) == (a & u, b & v)
                    if u != v:
                        w = evolve(x, 28)
                        assert (1-_bit(w, 205), 1-_bit(w, 218)) == (a & u, b & v)
                    r = MODE[q] | (evolve(x, 1) << 16)
                    for _ in range(7):
                        r = _step(r)
                    assert r == PACKET[q][(u ^ q) & (p | (q & (1-v)))]
            flip = evolve(lamp, 28) ^ (1 << (pivot-70))
            assert (_bit(evolve(flip, 4), pivot-78) ^ q) == 1-p
            assert _bit(evolve(flip, 5), pivot-80) == p
            assert _bit(evolve(z, 3), pivot-6) == 1-p


@cache
def _left():
    k = key()
    return "".join(str(_bit(k, (4302-i) % 4064)) for i in range(4064))


@dataclass(frozen=True)
class Installation:
    row: Row
    duration: int
    delay: int
    displacement: int
    extra: int
    turns: int
    drift: int

    @property
    def reply(self):
        return 8*self.delay+1


def compile_row(opcodes, state=4, *, batches=(), mask=1, amount=0, backend="auto"):
    """Install the exact finite patch of Dispatch.Code.row.

    Opcodes must describe a live five-state device. The counter
    compiler below supplies one such opcode stream.
    """
    _natural(amount, mask, state)
    if mask >= 32 or state >= 5:
        raise ValueError("expected a five-bit mask and a five-state packet")
    commands, banks = tuple(opcodes), tuple(batches)
    turns = len(commands)+sum(16+b.width for b in banks)
    drift = sum(3*(b.width+1) for b in banks)
    w = len(digits(amount))
    ticks = 13*turns+132+8*w
    r = (ticks+7)//8
    extra = 8*r-ticks
    d = 508*((18*r+1115)//508)
    offset = 19*turns+drift+190
    displacement = -16*w-offset+16*r-8*d-1
    # Each triangular inverse needs only material above its lowest
    # requested ray. The proven fixed tail supplies everything lower.
    data = cone(infinite(amount, 0), displacement+offset, 0)
    data = _drive(mask, data, backend)
    data = _dense(commands, data, backend)
    for b in reversed(banks):
        data = _batch(b, data, backend)
    data += _bits(PACKETS[state], 8)
    if extra:
        data = _back(data, extra, "0"*extra, backend)
    assert len(data) == 8-displacement
    return Installation(Row(data, left=_left()), r, d, displacement, extra, turns, drift)


def counter(table, state, horizon, *, backend="auto"):
    """Assemble the compact 26-tick literal checker and the guarded endpoint."""
    _natural(horizon)
    words = script(table, state, horizon)
    return compile_row((op for w in words for op in (w, 140453)), backend=backend)


class Replay(NamedTuple):
    answer: tuple
    guard: tuple
    terminal: tuple
    states: tuple
    enables: tuple
    carries: tuple
    copies: tuple


def replay(program, rounds=8, *, change=None):
    """Run a single exact light cone, including every tick of site zero.

    change=(opening, kind) toggles one physical cell. Kind is 'A' or
    'B' for a command, 'state' or 'carry' for the selected register.
    """
    _natural(rounds)
    if rounds < 1:
        raise ValueError("at least one opening is required")
    if change is not None:
        k, kind = change
        if k not in range(rounds) or kind not in ("A", "B", "state", "carry"):
            raise ValueError("invalid edit")
    event = program.reply+6
    end = event+8*(rounds-1)+28
    left = -end-8*rounds
    z = packed(cone(program.row, left, end+300))
    bits = bytearray()
    rows, commands, carries, copies = [], [], [], []
    # Locations are absolute physical sites. The packed word shifts
    # right by one site each tick because it uses Ruler.frame.
    for t in range(end+1):
        base = -left-t
        if t <= program.reply:
            bits.append(48+_bit(z, base))
        if t == program.extra+13*program.turns+132:
            i = base-6*program.turns-program.drift-58+program.extra-program.displacement
            guard = (_bit(z, i), _bit(z, i+1))
        if t == 8*program.duration:
            i = base+8*program.delay+1-8*program.duration
            terminal = (_bit(z, i), _bit(z, i+1))
        if t == program.reply:
            answer = first(bits.decode())
            if answer is None:
                raise AssertionError("missing temporal reply")
            if change is not None:
                offset = {"A": 255, "B": 270, "state": (269, 282)[answer[1]],
                          "carry": (241, 254)[answer[1]]}[kind]
                tick, site = event+8*k+(28 if kind == "carry" else 0), offset-8*k
        if change is not None and t >= event and t == tick:
            z ^= 1 << (base+site)
        for lag, target, a, b, invert in (
            (0, rows, 269, 282, 0), (0, commands, 255, 270, 0),
            (19, carries, 250, 279, 0), (28, copies, 241, 254, 1)
        ):
            n, rem = divmod(t-event-lag, 8)
            if not rem and 0 <= n < rounds:
                target.append((_bit(z, base+a-8*n) ^ invert, 1-_bit(z, base+b-8*n)))
        z ^= (z >> 1) | (z >> 2)
    return Replay(answer, guard, terminal, tuple(rows), tuple(commands), tuple(carries), tuple(copies))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    p = counter(table, State(0, args.x, 0), 1)
    print(replay(p, 4))
