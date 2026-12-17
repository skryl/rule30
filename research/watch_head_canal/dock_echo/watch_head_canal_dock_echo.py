"""Three stationary trials, including the first generated letter of 10."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.dock.watch_head_canal_dock import DETECTOR, MASK, OFFSETS, PATTERN, patch, walk
from research.watch_head_canal.dock_tag.watch_head_canal_dock_tag import read, trace


PROGRAM = Program(("10", ""))


def tick(length):
    return 2+76*(1 << (3*length))


def install(word):
    """Finite part above the lowest ray. Only original letters are written."""
    length = len(binary(word))
    if (length not in (1, 3, 5) and (length < 6 or length % 2)
            or word[0] != "1" or "1" in word[2::2] or "1" in word[6:]):
        raise ValueError("expected 1, 1a0, 1a0b0 or 1a0b0c with zero pairs")
    z = patch("000")
    bits = int(z.data[::-1], 2)
    for j, b in enumerate(word[1:6:2]):
        bits ^= int(b) << (OFFSETS[2]-OFFSETS[j])
    return Row(f"{bits:b}"[::-1], -tick(length)-OFFSETS[2])


@dataclass(frozen=True)
class Contact:
    command: int
    tick: int
    address: int
    generated: bool
    head: int


def verify(word):
    row = install(word)
    trace(3)
    z = int(row.data[::-1], 2)
    if walk(z >> (OFFSETS[2]+7), 1) >> 3 & 3 != 1:
        raise AssertionError("missing raw appendant")
    length = len(word)
    states = list(PROGRAM.states(word, length+2))
    if states[1] != (1, word[1:]+"10"):
        raise AssertionError("first write")
    out = []
    for j, d in enumerate(OFFSETS):
        command = 2*j+1
        phase, tape = states[command]
        k = 3*command
        t = 2*(launch(k, tape)-launch(0, word))
        if (phase, t) != (1, tick(length)+d):
            raise AssertionError("wrong timing")
        suffix = z >> (OFFSETS[2]-d)
        period = 2 << (k+1)
        if walk(suffix, period) != suffix ^ 1:
            raise AssertionError("wrong moving tap")
        at = walk(suffix, t % (2*period))
        head = int(tape[0])
        if read(at) != (k+1, head) or (at & MASK) != PATTERN+1-head:
            raise AssertionError("wrong stationary report")
        generated = command == length
        if generated:
            wait = 2*(launch(k, "00")-launch(0, word))
            if tape != "10" or t != wait+period or walk(suffix, wait % (2*period)) != at ^ 1:
                raise AssertionError("wrong generated contrast")
        out.append(Contact(command, t, k+1, generated, head))
        if head:
            break
    else:
        if states[-3:] != [(0, "10"), (1, "010"), (0, "10")]:
            raise AssertionError("missing productive loop")
    return out


def ordinary(word, flip=False, backend="auto"):
    """Every tick through the final candidate for this length.

    The diagnostic stops at the particular trial it tries to alter.
    """
    if len(word) > 6:
        raise ValueError("use at most six input bits for the finite replay")
    row = install(word)
    t = tick(len(word))
    index = (word[1::2]+"1").index("1") if flip else len(word)//2
    d = OFFSETS[min(index, 2)]
    edit = ((t, -d) if d else (t-1, -1)) if flip else None
    return first(row, DETECTOR, t+d, backend, flip=edit)[1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10000")
    parser.add_argument("--ordinary", action="store_true")
    args = parser.parse_args()
    for contact in verify(args.word):
        print(contact)
    if args.ordinary:
        print(args.word, ordinary(args.word), ordinary(args.word, flip=True))
