"""One generated Bridge symbol starts an infinite stationary Trio cycle."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.heddle_feed.double_relay_bobbin_track_heddle_feed import MEMORY, TICK, board, contact
from research.double_relay_bobbin_track.heddle_trio.double_relay_bobbin_track_heddle_trio import PINS, PROGRAM, decode, tick
from research.general.orbits.orbits import sample


def replay(raw, rounds=16, *, edit=None, backend="auto"):
    """Edit exactly one cell, either the upstream head or the input pin."""
    if edit not in (None, "upstream", "input") or type(rounds) is not int or rounds < 1:
        raise ValueError("expected legal edit and positive round count")
    x = board(raw, MEMORY, backend)
    incoming = TICK, 34
    tap = contact(MEMORY)
    edit_at = {"upstream": tap, "input": incoming, None: None}[edit]
    probes = [(*tap, 1), (*incoming, 1)]
    probes.extend((TICK+77+i, -5, 9) for i in range(11*rounds))
    _, (initial, received, *rows) = sample(x, probes, backend, flip=edit_at)
    if initial != raw[1] or int(received) != (int(initial) ^ (edit == "upstream")):
        raise AssertionError("unexpected moving tap or contact")
    # Observations on the edit tick are made before a possible change.
    tape = str(int(received) ^ (edit == "input")) + "1"
    writers = [-1, -1]
    result = []
    for i, row in enumerate(rows):
        k = len(result)
        current = decode(row)
        if i != tick(k):
            if current is not None:
                raise AssertionError(("extra", i, current))
            continue
        if current != (k % 3, tape) or row[5+PINS[k % 3]] != tape[0]:
            raise AssertionError((i, current, tape))
        result.append((i, tape, writers[0]))
        rule = PROGRAM[k % 3] if tape[0] == "1" else ""
        writers = writers[1:] + [k]*len(rule)
        tape = tape[1:]+rule
    if len(result) != 3*rounds:
        raise AssertionError("missing reads")
    return result


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", choices=["01", "10"])
    p.add_argument("--edit", choices=["upstream", "input"])
    a = p.parse_args()
    for i, queue, writer in replay(a.word, edit=a.edit, rounds=3):
        print(TICK+77+i, queue, "writer", writer)
