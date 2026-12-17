"""A generated Carousel answer and its two live companions enter Three."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.reel_three.double_relay_reel_three import WEST, code, read, update
from research.forward_loom.carousel.forward_loom_carousel import (ERASE, SOLVE, date, instructions, interventions,
                                   update as layer_step)
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row

WIRE = 16738796


def _keys(digits):
    return tuple(q for ch in digits for q in COMMANDS[int(ch)])


ALIGN = _keys("0000000220000100")
FRONT = _keys("02000100101200002000")
BACK = _keys("21100100000000")


def tail(visits, backend):
    """Western pins for the adapter plus the exact required period-38 prefix."""
    if visits < 1:
        raise ValueError("need at least one three-cell visit")
    west = "".join(WEST[j % 38] for j in reversed(range(10*(visits-1))))
    return preload(west + word(evolve(WIRE, 15), 24), 15, (0,), backend)


@lru_cache(maxsize=6)
def board(bits, depth, visits, result, backend):
    """Install through the last Carousel window, then the same strip for all inputs."""
    prefix = tuple(instructions(bits, depth))[:-len(ERASE)-len(SOLVE)]
    bridge = FRONT + BACK if result else SOLVE + ALIGN
    tape = load(prefix + bridge, tail(visits, backend), backend)
    return Row(tape+packet(0), -len(tape))


@dataclass(frozen=True)
class Trace:
    generated: str
    operands: str
    contact: tuple[int, int]
    answer: str
    edits: tuple[tuple[int, int], ...]
    first: tuple[int, int]
    strip: tuple[str, ...]


def replay(bits, depth=1, visits=6, *, result=False, replace=None,
           flip=False, backend="auto"):
    """Use a single physical trajectory. Optional diagnostic changes take
    place only at the incoming contacts or the exposed answer itself.
    """
    if flip and not result:
        raise ValueError("the output flip requires the result contact")
    row = board(bits, depth, visits, result, backend)
    start = date(depth, len(bits)-2*depth-3)
    final = start+1767
    exposed = final-4 if result else final
    contact = (13*exposed, 7-6*exposed)
    tick = 13*final+327
    origin = -6*final-153
    incoming = [(13*start, a-6*start, 1) for a in (4, 6, 7)]
    edits = ()
    if replace is not None:
        _, raw = sample(row, incoming, backend)
        edits = tuple(interventions(start, "".join(raw), replace))
    outgoing = [(contact[0], a-6*exposed, 1) for a in ((5, 6, 7) if result else (4, 6, 7))]
    if flip:
        _, current = sample(row, outgoing, backend, flips=edits)
        if current[:2] != ["0", "0"]:
            raise ValueError("the editable answer requires both carried operands high")
        edits += (contact,)
    checks = [(tick+6*k, origin-4*k, 11) for k in range(visits)]
    _, samples = sample(row, incoming + outgoing + checks, backend, flips=edits)
    generated = "".join(samples[:3])
    reference = bits
    for _ in range(depth):
        reference = layer_step(reference)
    if reference[-3:] != generated:
        raise AssertionError("source did not produce the requested window")
    operands = generated if replace is None else replace
    answer = samples[5]
    packet_bits = "".join(str(int(x) ^ result) for x in samples[3:5]) + answer
    if packet_bits != operands[1:] + layer_step(operands):
        raise AssertionError("gate did not generate the requested answer")
    expected = packet_bits[:2] + str(int(answer) ^ flip)
    strip = []
    for raw in samples[6:]:
        v = int(raw[::-1], 2)
        if v != code(expected):
            raise AssertionError(f"expected regenerated {expected}, got packet {v}")
        strip.append(read(v))
        expected = update(expected)
    return Trace(generated, operands, contact, answer, edits, (tick, origin), tuple(strip))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00101")
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--visits", type=int, default=6)
    parser.add_argument("--replace")
    parser.add_argument("--result", action="store_true")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    print(replay(args.bits, args.depth, args.visits, result=args.result or args.flip,
                 replace=args.replace, flip=args.flip))


if __name__ == "__main__":
    main()
