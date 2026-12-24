"""A fixed 58-tick input forces one 293-ray repeating continuation.

The search uses scalar binary XOR for each time in the two-column
boundary. It is independent of the packed prefix XOR in the Lean proof.
"""

from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim as rim
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Search(NamedTuple):
    classes: int
    discarded: int
    merges: tuple


class Witness(NamedTuple):
    depth: int
    word: int
    first_difference: int


def advance(port, bit):
    """Each trit gives the center bit and the OR with its eastern neighbor."""
    if len(port) != 58 or set(port) - set("012") or bit not in (0, 1):
        raise ValueError("need 58 trits and one starting bit")
    out = []
    current = bit
    for symbol in port:
        out.append("2" if current else "1" if symbol == "2" else "0")
        current ^= int(symbol != "0")
    return "".join(out), current == bit


def key(port):
    pair = port + port
    return min(pair[i:i+58] for i in range(58))


def explore():
    """All extendible boundaries up to rotation, including all finite branches."""
    queue = deque([(rim.MODE, 0)])
    seen = {key(rim.MODE): (rim.MODE, 0)}
    discarded, merges = 0, []
    while queue:
        port, d = queue.popleft()
        for bit in (0, 1):
            child, closed = advance(port, bit)
            if not closed or child[:29] == child[29:]:
                raise AssertionError(("unexpected boundary", d, port, child))
            if child.count("0") % 2:
                # The next bit cannot return after 58 ticks, for either choice.
                discarded += 1
                continue
            tag = key(child)
            if tag in seen:
                old, depth = seen[tag]
                merges.append((d+1, depth, (old+old).index(child)))
            else:
                seen[tag] = child, d+1
                queue.append((child, d+1))
    return Search(len(seen), discarded, tuple(merges))


def alternative():
    """Follow every deviation, even if it merges with an earlier path."""
    frontier = []
    port = rim.MODE
    for j in range(293):
        bit = (rim.CELL >> j) & 1
        other, closes = advance(port, 1-bit)
        if not closes:
            raise AssertionError("rail failed to close")
        word = (rim.CELL & ((1 << j)-1)) | ((1-bit) << j)
        frontier.append((other, Witness(j+1, word, j)))
        port, _ = advance(port, bit)
    if port != rim.MODE[9:] + rim.MODE[:9]:
        raise AssertionError("wrong outgoing phase")
    longest = Witness(0, 0, 0)
    while frontier:
        port, state = frontier.pop()
        if port[:29] == port[29:]:
            raise AssertionError(("period drop", state))
        if state.depth > longest.depth:
            longest = state
        if port.count("0") % 2:
            continue
        for b in (1, 0):
            child, closed = advance(port, b)
            if not closed:
                raise AssertionError("inconsistent boundary")
            frontier.append((child, Witness(state.depth+1, state.word | (b << state.depth),
                                             state.first_difference)))
    return longest


def board(state=None):
    """At zero the row has exactly the input boundary of a Rim plate."""
    stock = rim.west(0)
    if state is None:
        return Row("", 0, stock, stock[::-1])
    # Ray 1 is physical site -1. Preserve the original phase further west.
    d = state.depth % len(stock)
    return Row(f"{state.word:0{state.depth}b}", -state.depth,
               stock[d:]+stock[:d], stock[::-1])


def replay(state, backend="auto"):
    """Unedited light cones, including one ray past the returning strip."""
    w = state.depth+1
    windows = [(t, t-w, w+2) for t in range(117)]
    reports = []
    for row in (board(), board(state)):
        engine, values = sample(row, windows, backend)
        trits = "".join("2" if v[-2] == "1" else v[-1] for v in values)
        if trits != rim.MODE*2+rim.MODE[0]:
            raise AssertionError("incorrect incoming rail phase")
        for i in range(59):
            if values[i][1:] != values[i+58][1:]:
                raise AssertionError(("period failure", i))
        reports.append(all(values[i][0] == values[i+58][0] for i in range(59)))
    if reports != [True, False]:
        raise AssertionError(("expected loss at the next ray", reports))
    return engine, state.depth, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--graph", action="store_true")
    args = parser.parse_args()
    if args.graph:
        print(explore())
    witness = alternative()
    print(witness)
    print(replay(witness))
