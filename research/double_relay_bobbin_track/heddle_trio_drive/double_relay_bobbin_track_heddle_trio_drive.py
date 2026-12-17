"""Replay a 696-rule cyclic tag table and read its actual writes from nine cells."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.heddle_priority.double_relay_bobbin_track_heddle_priority import TURNS, board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def program(bits):
    if len(binary(bits)) != 4:
        raise ValueError("expected four program bits")
    slots = dict(zip(TURNS, bits))
    return tuple(rule for i in range(232)
                 for rule in ("01", "1", "11" if slots.get(i) == "0" else "01"))


def scan(window):
    """Return slot in the triple, complete tape and actual write at sites -5..3."""
    if len(binary(window)) != 9:
        raise ValueError("expected nine cells")
    a, b, c, d = window[5:]
    match window[:5]:
        case "01100":
            return 0, c+b, a+b if c == "1" else ""
        case "11010":
            return 1, a if b == "1" else a+b+c, a
        case "00110":
            return 2, b if b == "1" else b+c+a, d+a if b == "1" else ""
    return None


def replay(bits, laps=2, *, east="", right="0", backend="auto"):
    """No queue information is passed to the Rule 30 reader."""
    if type(laps) is not int or laps < 1:
        raise ValueError("expected positive lap count")
    table = program(bits)
    x = board(bits, east, right)
    _, rows = sample(x, [(t, -5, 9) for t in range(2552*laps)], backend)
    tape = "01"
    observations = []
    for t, row in enumerate(rows):
        result = scan(row)
        k = len(observations)
        if t != 11*(k//3) + (0, 3, 5)[k % 3]:
            if result is not None:
                raise AssertionError(("extra", t, result))
            continue
        write = table[k % len(table)] if tape[0] == "1" else ""
        if result != (k % 3, tape, write) or row[(7, 5, 6)[k % 3]] != tape[0]:
            raise AssertionError((t, k, result, tape, write))
        observations.append(result)
        tape = tape[1:] + write
    if len(observations) != len(table)*laps:
        raise AssertionError("missing command")
    return observations


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--laps", type=int, default=2)
    args = parser.parse_args()
    records = replay(args.bits, args.laps)
    print(len(records), "commands")
    for n in TURNS:
        _, tape, write = records[3*n+2]
        print("turn", n, "tape", tape, "write", write or "-")
