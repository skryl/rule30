"""A generated moving phase bit and one-cell source-letter substitution.

Run the ordinary Rule 30 program first. Two separate diagnostic paths
change just one cell. The first always toggles the cursor of the selected
letter. The second selects a register of that letter using the observed
cursor. Its entire streamed epoch-three output matches the altered source.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop import shuttle
from research.general.lamp_stop.loom import seed
from research.general.orbits.orbits import sample
from research.general.trit_latch.trit_latch import PATTERN


def port(m, i, offset=0):
    """Physical time and site at the selected command pair."""
    first = 16*(i+1)+offset
    return 216*first+218, 1+110*(m-first-2)+116


def history(data, t, j):
    return "".join(data[k, j, 1] for k in range(t-2, t+1))


def select(p, b):
    if p != b:
        return 0
    return 8 if b == "1" else 14


def toggle(c):
    return "1" if c == "0" else "0"


@dataclass(frozen=True)
class Report:
    backend: str
    cursors: str
    inverted: str
    cursor_cut: tuple
    letter_cut: tuple
    fresh: str
    ordinary: tuple
    altered: tuple
    hits: tuple
    changed: tuple


def replay(word, index, periods=3, backend="auto"):
    if not 0 <= index < len(word):
        raise ValueError("select a zero-based index within the input")
    commands = shuttle.commands(word)
    row = seed(commands, periods)
    m, n = len(commands), len(shuttle.tickets(word))
    first = 216*m+21
    end = first+17*periods
    windows = [(k, -6, 8) for k in range(end)]
    windows.extend(shuttle.late(m, k) for k in range(n))
    windows.append(shuttle.last_phase(m))
    starts = [port(m, i) for i in range(len(word))]
    options = [port(m, index, off) for off in (8, 14)]
    for t, j in starts + options:
        windows.extend((k, j, 1) for k in range(t-2, t+1))
    windows.sort()

    def trace(edit=None):
        name, samples = sample(row, windows, backend, flip=edit)
        data = dict(zip(windows, samples))
        marks = [history(data, t, j) for t, j in starts]
        assert all(v[:2] == "00" for v in marks)
        hits = tuple(k for k in range(end) if data[k, -6, 8] == PATTERN)
        return name, data, "".join(v[-1] for v in marks), hits

    # All three cases use the same initial row. The sampler reports the
    # value at the intervention time before performing the one toggle.
    name, data, marks, hits = trace()
    ordinary = shuttle.stream_at(data, m, n)
    assert ordinary == shuttle.source(word)[3]
    assert marks[0] == "1"
    for i, b in enumerate(word[:-1]):
        assert marks[i+1] == (marks[i] if b == "1" else toggle(marks[i]))

    b = word[index]
    replacement = word[:index]+toggle(b)+word[index+1:]
    cursor = starts[index]
    target = port(m, index, select(marks[index], b))
    fresh = history(data, *target)
    assert fresh == "00"+toggle(b)
    cut = trace(cursor)
    _, revised, flipped, changed = cut if cursor == target else trace(target)
    assert flipped == cut[2] == marks[:index+1]+"".join(toggle(c) for c in marks[index+1:])
    assert changed == cut[3]
    altered = shuttle.stream_at(revised, m, n)
    assert altered == shuttle.source(replacement)[3]
    assert altered[1] != ordinary[1]
    train = tuple(range(first, end, 17))
    assert (hits, changed) == ((train, ()) if shuttle.exhaustion(shuttle.source(word))
                               else ((), train))
    return Report(name, marks, flipped, cursor, target, fresh, ordinary, altered, hits, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("index", type=int)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--periods", type=int, default=3)
    args = parser.parse_args()
    info = replay(args.word, args.index, args.periods, args.backend)
    print(info.backend, "cursors", info.cursors, "after the selected letter", info.inverted)
    print("Cursor edit", info.cursor_cut, "letter edit", info.letter_cut, "pin", info.fresh)
    print("Original", len(info.ordinary[0]), "bits at phase", info.ordinary[1], "pulses", info.hits)
    print("Changed ", len(info.altered[0]), "bits at phase", info.altered[1], "pulses", info.changed)
