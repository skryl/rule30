"""Two independent contacts and a stationary read of a generated tag queue.

The Rule 30 installer copies two complemented input bits onto one fixed
periodic field. The site-2 detector reads every tick. Queue and head
samples are a separate audit against the actual cyclic-tag trajectory.
"""
import argparse
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("10", "", "0", "1", "1", "10", "0", "111"))
WEST = "".join(bit(57-i) for i in range(143))
EAST = "".join(bit(87+i) for i in range(143))
TICKS = (5, 6, 16, 19, 28, 34, 37, 39)
SITES = (25, 25, 41, 25, 41, 25, 41, 25)


def install(word):
    if len(binary(word)) != 4 or word[1::2] != "11":
        raise ValueError("expected a1b1")
    data = [bit(38+j) for j in range(20, 49)]
    data[0], data[-1] = str(1-int(word[0])), str(1-int(word[2]))
    return Row("".join(data), 20, WEST, EAST)


def stamp(j):
    return 44*(natural(j)//8)+TICKS[j % 8]


def panel(strip):
    """Raw queue readout at a live turn, strip beginning at site two."""
    if strip[41-2] == "0":
        return strip[25-2]
    return strip[25-2]+strip[41-2]+str(1-int(strip[47-2]))+strip[26-2]


@dataclass(frozen=True)
class Reading:
    edit: tuple[int, int] | None
    empty: int | None
    loss: int | None
    heads: str
    queues: tuple[str, ...]
    column: str


def replay(word, *, rounds=4, edit_round=None, backend="auto"):
    """Optional head change at tick 44*edit_round+5 on a comparison copy."""
    row = install(word)
    if natural(rounds) < 3:
        raise ValueError("use at least three rounds")
    edit = None
    if edit_round is not None:
        if natural(edit_round)+3 > rounds:
            raise ValueError("keep three rounds from the edit")
        if edit_round and word != "1111":
            raise ValueError("late edits need the productive input")
        edit = (44*edit_round+5, 25)
    _, data = sample(row, ((t, 2, 46) for t in range(44*rounds)), backend, flip=edit)
    if edit:
        # sample returns the row before the change on its own tick.
        t, site = edit
        i = site-2
        data[t] = data[t][:i]+str(1-int(data[t][i]))+data[t][i+1:]
    column = "".join(v[0] for v in data)
    loss = first_end(column, "00")
    if loss != first_break(column):
        raise AssertionError("first 00 and first missing high disagree")

    # Source audit starts only after installation, evolution and detection.
    states = list(PROGRAM.states(word, 8*rounds-1))
    if edit:
        i = 8*edit_round
        phase, tape = states[i]
        changed = str(1-int(tape[0]))+tape[1:]
        states[i:] = PROGRAM.states(changed, 8*rounds-1-i, phase)
    heads, queues = [], []
    empty = None
    for j, (phase, tape) in enumerate(states):
        if not tape:
            empty = j
            break
        strip = data[stamp(j)]
        head = strip[SITES[phase]-2]
        if head != tape[0]:
            raise AssertionError(("wrong head", j, tape, head))
        heads.append(head)
        if phase == 0:
            every = panel(strip)
            if every != tape:
                raise AssertionError(("wrong stored queue", j, tape, every))
            queues.append(every)
    if loss != (None if empty is None else stamp(empty)):
        raise AssertionError(("missed first empty command", empty, loss))
    if column[:loss] != (BEAT*(4*rounds))[:loss]:
        raise AssertionError("clock mismatch before halt")
    return Reading(edit, empty, loss, "".join(heads), tuple(queues), column)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("word", choices=("0101", "0111", "1101", "1111"))
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--edit-round", type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    x = replay(args.word, rounds=args.rounds, edit_round=args.edit_round, backend=args.backend)
    print(f"input {args.word}, change {x.edit}, heads {x.heads}")
    print("live returns", " → ".join(x.queues))
    print(f"first empty command {x.empty}, first site-2 double zero {x.loss}")


if __name__ == "__main__":
    main()
