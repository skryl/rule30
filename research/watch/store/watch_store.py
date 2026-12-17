"""Run a Rule 30 NAND accumulator and read back two cleared input bits."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.watch.program.watch_program import WALL, STABLE, hold, plan
from research.general.watched.watched import locked, number, tick

INITIAL = 0x7735
PASSES = (173, 373, 217, 107, 183, 71, 165, 145, 55, 293, 325, 229, 125, 247, 297, 233)
ADDRESSES = (132, 126, 104, 106, 169, 76, 159, 42, 70, 79, 197, 58, 111, 187, 93, 205)

PACKETS = {
    "1": (3,) * 25,
    "0": (91, 3, 3),
    "?": (0, 94, 3),
    "-": (95, 3),
}
FINAL = (0, 54, 3)


def assemble(instructions, tail=FINAL):
    """Code 0 and 1 as NAND inputs, ? as a conditional exit, - as clear."""
    if any(a not in PACKETS for a in instructions):
        raise ValueError("expected characters in 01?-")
    return tuple(c for a in instructions for c in PACKETS[a]) + tuple(tail)


def apply(instruction, q):
    if instruction == "?":
        return None if q else 0
    if instruction == "-":
        return 0
    return 1 - (int(instruction) & q)


def recall(g, a, b):
    """The initial right word stays fixed for every gate and input."""
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a four-bit opcode and two one-bit inputs")
    return assemble(f"{a}{b}-", hold(PASSES[g]))


def undo(word, count):
    """Recover the initial word and all instructions from a later right word."""
    if count < 0 or word < 0:
        raise ValueError("negative argument")
    x = word << 1
    pulses = bytearray()
    for _ in range(100 * count):
        y = 0
        for _ in range(x.bit_length() + 1):
            y = (x >> 1) ^ ((y >> 1) | (y >> 2))
        pulses.append((x ^ (y | (y >> 1))) & 1)
        x = y
    pulses.reverse()
    names = {plan(c): a for a, c in PACKETS.items()}
    try:
        commands = "".join(names[bytes(pulses[i:i + 100])]
                           for i in range(0, len(pulses), 100))
    except KeyError as error:
        raise ValueError("not a stored instruction history") from error
    if x & 1:
        raise ValueError("not an initial word")
    return commands, x >> 1


@dataclass(frozen=True)
class Replay:
    visits: tuple
    first: int | None
    stable: int | None

    @property
    def status(self):
        if self.first is not None:
            return f"first 01 at tick {self.first}"
        if self.stable is not None:
            return f"permanent silence proved at tick {self.stable}"
        return "no hit yet, later outcome unknown"


@lru_cache(maxsize=128)
def _back(row, section):
    """Reconstruct a strip using whole time columns, low bit earliest.

    If C and R are columns in the strip, Rule 30 determines the column
    to the left as next(C) XOR (C OR R). The final row supplies the
    missing last bit of next(C). Emit the earliest bit of C per column.
    """
    if not section:
        return bytes(row)
    current = int(section[::-1].translate(bytes.maketrans(b"\0\1", b"01")), 2)
    right = 0
    last = 1 << (len(section) - 1)
    previous = bytearray(len(row))
    for j, value in enumerate(row):
        previous[j] = current & 1
        nxt = (current >> 1) | (last if value else 0)
        current, right = nxt ^ (current | right), current
    return bytes(previous)


def left_cone(commands, size):
    """Only sites inside the physical cone need backward compilation."""
    row = (WALL * ((size + 154) // 155))[:size]
    controls = plan(commands)
    for j in range(len(controls), 0, -4096):
        row = _back(row, controls[max(0, j - 4096):j])
    return row


def physical(commands, word, ticks, flip=None):
    """Full cone from five cells left of the detector through the growing suffix."""
    margin = ticks + 5
    size = margin + 1
    left = left_cone(commands, size)
    row = int(left[:size].translate(bytes.maketrans(b"\0\1", b"01")), 2)
    row |= word << (margin + 2)
    for t in range(ticks + 1):
        if flip and t == 300:
            row ^= 1 << (margin + flip)
        yield row >> (margin - 5)
        row = (row << 1) ^ (row | (row >> 1))


def replay(instructions, word=INITIAL, *, gate=None, flip=False):
    """Check the full cone against both the pulse and accumulator models."""
    if word < 0 or not locked(word):
        raise ValueError("initial word must be in the register set")
    if gate is not None:
        if word != INITIAL or len(instructions) != 2:
            raise ValueError("recall needs exactly two inputs and the usual initial word")
        commands = recall(gate, *map(int, instructions))
        instructions += "-"
    else:
        commands = assemble(instructions)
    if flip and gate is None:
        raise ValueError("the diagnostic needs a recall opcode")
    diagnostic = ADDRESSES[gate] if flip else None
    pulses = plan(commands)
    horizon = len(pulses) + (800 if gate is not None else 20)
    q = word & 1
    x = word << 1
    stable = None
    visits = []
    for t, row in enumerate(physical(commands, word, horizon, diagnostic)):
        if t < len(pulses):
            c = pulses[t]
        else:
            phase = (t - len(pulses)) % 10
            c = (958 >> phase) & 1
            if phase == 0 and (x & 8191) in STABLE and stable is None:
                stable = t
        if flip and t == 300:
            x ^= 1 << (diagnostic - 1)
        assert row >> 5 == (x << 1) | c
        if t % 100 == 0 and t <= 100 * len(instructions):
            i = t // 100
            w = row >> 7
            assert w & 1 == q and locked(w)
            visits.append((t, row & 1, w))
            if i < len(instructions):
                token = instructions[i]
                if token in "01":
                    assert row & 1 == int(token)
                q = apply(token, q)
        if (row >> 5) & 3 == 2:
            assert stable is None
            return Replay(tuple(visits), t, None)
        x = tick(c, x)
    return Replay(tuple(visits), None, stable)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("instructions", nargs="?", default="111?01")
    p.add_argument("--word", type=number, default=INITIAL)
    p.add_argument("--recall", type=number, nargs=3, metavar=("OP", "A", "B"))
    p.add_argument("--flip", action="store_true", help="change the selected archive cell at tick 300")
    args = p.parse_args()
    instructions = args.instructions
    gate = None
    if args.recall:
        gate, a, b = args.recall
        instructions = f"{a}{b}"
    result = replay(instructions, args.word, gate=gate, flip=args.flip)
    print("tick | site -5 | accumulator | right word length")
    for t, bit, w in result.visits:
        print(f"{t:4d} | {bit:7d} | {w & 1:11d} | {w.bit_length():17d}")
    t, _, final = result.visits[-1]
    if not args.flip:
        history, start = undo(final, t // 100)
        print(f"Recovered {history!r} and initial {start:#x} from the right word")
    if gate is not None:
        print(f"Site {ADDRESSES[gate]} at tick 300 holds {(final >> (ADDRESSES[gate]-2)) & 1}")
    print(result.status)


if __name__ == "__main__":
    main()
