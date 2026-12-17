"""The eight-rule Latch with literal Weave.input on the masked Positive circuit.

Slot k consumes raw command k of the original tape. Only residue 16 mod 32
is enabled. The independent source audit uses the genuine queue, including
appendants. In --edges mode each distinct slot transition is checked once
on a blank eastern continuation. In --raw mode every evolving eastern bit
needed by the requested horizon is carried to the next slot.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import (
    PLATE_START, PLATE_WIDTH, cyclic_stock, packet, plate,
)
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import GAP, PACKETS, SENSOR, bits
from research.general.rule30.rule30 import Row, binary
from research.track_lyric.interval.track_lyric_interval import B, PLATE, PROGRAM, SPARSE, audit, protected
from research.track.signal.track_signal import encode


def mask(k):
    return k % 32 == 16


def commands(word):
    tape = encode(binary(word))
    if not tape:
        raise ValueError("expected a nonempty word")
    return tape, tape[1:]+"E"


@dataclass(frozen=True)
class Slot:
    packet: int
    command: str
    active: bool
    pulse: bool
    after: int


def trace(word, count=None):
    """Predict each slot independently from the literal binary queue."""
    tape, code = commands(word)
    n = len(tape)
    count = n+1 if count is None else count
    if count < 1:
        raise ValueError("expected at least one slot")
    saved = True
    state = PROGRAM.states(tape, n)
    phase, current = next(state)
    emitted = ""
    for k in range(count):
        if k < n:
            head = current[0]
            if phase != k % 8 or head != tape[k]:
                raise AssertionError(("original command", k, phase, current))
            old = packet(head, saved, True)
            wrote = PROGRAM.rules[phase] if head == "1" else ""
            emitted += wrote
            phase, current = next(state)
            if current != tape[k+1:]+emitted:
                raise AssertionError(("generated suffix", k, current))
            if mask(k) and head == "1":
                saved = False
            if saved != ("1" not in emitted[26::48]):
                raise AssertionError(("generated register", k, emitted))
            new = (packet(current[0], saved, True) if k+1 < n else
                   packet("11" if saved else "", saved, False))
            yield Slot(old, code[k], mask(k), False, new)
        else:
            q = ("1" if (k-n) % 2 else "11") if saved else ""
            after = ("11" if q == "1" else "1") if saved else ""
            yield Slot(packet(q, saved, False), "R", False, not saved,
                       packet(after, saved, False))


def probes():
    return tuple((SPARSE+shift+offset, SENSOR, 1)
                 for shift in (0, GAP)
                 for offset in sorted([486]+[82+505*i for i in range(8)]))


def step(slot, east, backend):
    """Run the exact cone for one 524288-tick physical transition."""
    west = cyclic_stock(slot.command, int(not slot.active), backend, positive=True)
    if east[:8] != bits(PACKETS[slot.packet], 8):
        raise AssertionError(("start packet", slot, east[:8]))
    windows = [(PLATE, PLATE_START, PLATE_WIDTH), (PLATE+19, -8, 1),
               *probes(), (B, 0, len(east)-B)]
    name, values = sample(Row(west+east, -len(west)), windows, backend)
    spatial, pin, *middle, future = values
    if future[:8] != bits(PACKETS[slot.after], 8):
        raise AssertionError(("returned packet", slot, future[:8]))
    if not (slot.pulse == (pin == "1") == (spatial == plate(backend)) ==
            ("".join(middle) == "101111111"*2)):
        raise AssertionError(("alarm", slot, pin, "".join(middle)))
    return name, future


@lru_cache(maxsize=64)
def edge(slot, backend="auto"):
    """A single local slot check. The Lean result covers every east."""
    return step(slot, bits(PACKETS[slot.packet], 8)+"0"*B, backend)[0]


def replay(word, count=None, backend="auto", *, data="", edges=False):
    slots = tuple(trace(word, count))
    if edges and data:
        raise ValueError("supply eastern data only for full replay")
    east = (bits(PACKETS[slots[0].packet], 8)+binary(data))
    if not edges:
        east = east.ljust(B*len(slots)+8, "0")[:B*len(slots)+8]
    for slot in slots:
        if edges:
            engine = edge(slot, backend)
        else:
            engine, east = step(slot, east, backend)
    return engine, tuple(k*B+PLATE for k, slot in enumerate(slots) if slot.pulse)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("words", nargs="*", default=["00000", "00100"])
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--edges", action="store_true", help="check distinct slot transitions")
    modes.add_argument("--raw", action="store_true", help="carry the full eastern cone")
    cli.add_argument("--count", type=int)
    cli.add_argument("--backend", default="auto")
    opts = cli.parse_args()
    for word in opts.words:
        answer, positive = audit(word)
        slots = tuple(trace(word, opts.count))
        print("input", word, "first source triple", answer.first, "in family", protected(word))
        print("literal tape", encode(word), "slot count", len(slots))
        print("active slots", [k for k, slot in enumerate(slots) if slot.active])
        dates = tuple(k*B+PLATE for k, slot in enumerate(slots) if slot.pulse)
        if dates != tuple(k*B+PLATE for k in range(8*len(word), len(slots)) if positive):
            raise AssertionError(("source disagreement", word))
        print("predicted plate dates", dates)
        if opts.raw or opts.edges:
            mode = "slot transitions" if opts.edges else "full cone"
            print(mode, *replay(word, opts.count, opts.backend, edges=opts.edges))
    if opts.edges:
        print("distinct physical transitions", edge.cache_info().misses)


if __name__ == "__main__":
    main()
