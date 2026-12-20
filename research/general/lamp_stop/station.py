"""Replay the stationary NAND and its physical site-3 oscillator.

Ordinary runs need only a single column to detect the break.
The additional probes and all edits test the proposed circuit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits import orbits
from research.quick_stop.binary import quick_stop_binary as pairs
from research.quick_stop.chord.quick_stop_chord import board
from research.quick_stop.free.quick_stop_free import ARMED, EARLY, choose, install
from research.quick_stop.queue import quick_stop_queue as queue


@dataclass(frozen=True)
class Result:
    backend: str
    report: int | None
    triples: tuple[str, ...]
    outputs: str
    upstream: tuple[str, ...]


def sensors(rows):
    """Two fixed detectors, each checked on every tick."""
    column = "".join(row[3] for row in rows)
    reports = [t for t in range(4, len(column)) if column[t-4:t+1] == "11101"]
    assert reports == [i for i, row in enumerate(rows) if row[:5] == "11011"]
    assert len(reports) <= 1
    end = reports[0] if reports else len(rows)
    assert column[:end] == (EARLY*(end//11+1))[:end]
    if reports:
        for t in range(end, len(column)-44):
            assert column[t:t+34] != column[t+11:t+45]
        return end
    return None


def read(row, end, backend, edits=()):
    # orbit_fast samples just before applying an edit.
    return orbits.sample(row, ((t, 0, 28) for t in range(end+1)),
                         backend, flips=edits)


def replay(row, cycles, *, backend="auto", edits=(), compare=True):
    """Run at least three startup trials. All tested families start with misses."""
    if cycles < 4:
        raise ValueError("need at least one trial after startup")
    name, rows = read(row, 11*cycles+76, backend)
    report = sensors(rows)
    triples, outputs = [], []
    for k in range(cycles):
        t = 11*k
        assert int(rows[t][1:21][::-1], 2) == ARMED
        issued = choose(int(rows[t][21:28][::-1], 2))
        if k < 3:
            if issued:
                raise ValueError("the clock issued before the first warm gate")
            continue
        triple = rows[t+2][21:24]
        triples.append(triple)
        a, b, c = map(int, triple)
        assert (a or b) and (not a or not b or c)
        g = int(rows[t+3][22])
        outputs.append(str(g))
        assert g == a ^ (b | c) == 1 - (a & c)
        assert int(rows[t+32][3]) == a & c
        assert issued == 2*(1-g)
        if issued:
            assert report == t+32
            break
        assert all({r[i] for r in rows[t:t+11]} == {"0", "1"} for i in range(21, 24))
        assert rows[t+3][21] == "0" and rows[t+5][21] == "1"
        assert rows[t+6][22] == "0"
    if report is not None and report > 11*(cycles-1)+32:
        raise ValueError("increase cycles to include the observed issue")
    upstream = []
    if report is not None:
        t = report-32
        for edit in edits:
            _, copy = read(row, report+64, backend, (edit,))
            assert sensors(copy) is None
            assert copy[t+3][22] == "1"
            upstream.append(copy[t+2][21:24])
        if t >= 44:
            assert rows[t-8][22] == "1" and rows[t-5][22] == "0"
            assert rows[t+1][21] == "0" and rows[t+2][21] == "1"
            assert rows[t+3][22] == "0"
            if compare:
                # Three independent one-cell comparisons.
                _, early = read(row, report+64, backend, ((t-8, 22),))
                assert sensors(early) == report-11 and early[t+2][21] == "0"
                _, blocked = read(row, report+10, backend, ((t+2, 21),))
                assert sensors(blocked) is None and blocked[t+3][22] == "1"
                _, held = read(row, report+10, backend, ((t+3, 22),))
                assert sensors(held) is None
                if triples[-1] == "101":
                    _, right = read(row, report+10, backend, ((t+2, 23),))
                    assert sensors(right) is None and right[t+3][22] == "1"
    if compare:
        # Test all input settings from a common warm snapshot.
        for a, c in product("01", repeat=2):
            target = a+str(1-int(a))+c
            changed = [(35, 21+i) for i in range(3) if triples[0][i] != target[i]]
            _, copy = read(row, 75, backend, changed)
            stop = a == c == "1"
            assert sensors(copy) == (65 if stop else None)
            assert copy[36][22] == str(int(not stop))
            if not stop:
                assert int(copy[44][1:21][::-1], 2) == ARMED
        _, release = read(row, 110, backend, ((36, 22),) if outputs[0] == "1" else ())
        assert sensors(release) == 65
    return Result(name, report, tuple(triples), "".join(outputs), tuple(upstream))


def source(word, backend="auto"):
    if word not in ("1", "0001", "0100"):
        raise ValueError("use one of the three generated-head examples")
    machine = queue if word == "1" else pairs
    probes = machine.CHANGES[word]
    result = replay(machine.encode(word), 140, backend=backend,
                    edits=(probes["writer"], probes["child"]))
    assert result.report == machine.DATES[word]
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    for word in ("1", "0001", "0100"):
        result = source(word, args.backend)
        print(result.backend, word, "break", result.report, "terminal ABC",
              result.triples[-1], "after writer or child change", *result.upstream)
    for title, row, cycles in [("short", install(), 124),
                               ("quiet", install(0x1AAA5A8E), 128)]:
        result = replay(row, cycles, backend=args.backend)
        print(title, result.backend, "warm trials", len(result.triples),
              "break", result.report, "triples", *sorted(set(result.triples)))
    if args.long:
        result = replay(install(board().initial(66)), 1007, backend=args.backend)
        print("long", result.backend, "warm trials", len(result.triples),
              "break", result.report, "triples", *sorted(set(result.triples)))


if __name__ == "__main__":
    main()
