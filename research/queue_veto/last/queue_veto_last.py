"""Replay exact two-tap recognition one command before exhaustion.

The finite checks enumerate the authenticated launch trajectory using an
independent cyclic-tag interpreter. They do not provide a local synchronizer.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE, cone, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Program, Row, binary


def code(word):
    return "".join("0"+b+"01" for b in binary(word))


def expand(program):
    return Program(tuple(v for u in program.rules for v in ("", "", code(u), "")))


def seed(program, word):
    data = "1"+code(word)
    table = "".join(expand(program).rules)
    halves = (len(table)+1)//2
    period = 1 << (halves+max(1, halves.bit_length()))
    return Row(data+table, -len(data), wall(0), "0"), period


def inspect_source(program, word, steps):
    """Run both source and compiled tag system, including any final empty tape."""
    actual = list(expand(program).states("1"+code(word), 4*steps+1))
    for i, (phase, tape) in enumerate(program.states(word, steps)):
        if actual[4*i+1] != (4*phase+1, code(tape)):
            raise AssertionError(("bad simulation", i, actual[4*i+1], phase, tape))
    for j, (phase, tape) in enumerate(actual):
        if "11" in tape or tape.endswith("0"):
            raise AssertionError(("invalid shape", j, tape))
        hit = (age(0, tape) % 8 == 1)
        if hit != (tape == "1"):
            raise AssertionError(("wrong low bits", j, tape))
        if hit and (phase % 4 or j % 4 or actual[j+1][1]):
            raise AssertionError(("not terminal", j, tape))
    return actual


def _windows(row, windows, backend):
    if backend != "packed" and (backend != "auto" or EXE.is_file()):
        return sample(row, windows, backend)
    low = min(site-t for t, site, width in windows)
    high = max(site+t+width for t, site, width in windows)
    bits = int(cone(row, low, high)[::-1], 2)
    at = 0
    result = []
    for t, site, width in windows:
        while at < t:
            bits ^= bits >> 1 | bits >> 2
            at += 1
        value = (bits >> (site-t-low)) & ((1 << width)-1)
        result.append(f"{value:0{width}b}"[::-1])
    return "packed", result


def locate(row, period, last, backend):
    """Recover the actual easternmost differing moving sites from raw cones."""
    width = (period << (last+1)) + 534-row.start
    windows = [(t, t-width+1, width) for t in [0]+[period << j for j in range(last+1)]]
    _, values = _windows(row, windows, backend)
    start = int(values[0], 2)
    taps = []
    for value in values[1:]:
        diff = start ^ int(value, 2)
        if not diff:
            raise AssertionError("missing tap")
        taps.append(1-(diff & -diff).bit_length())
    if not all(a > b for a, b in zip([0]+taps, taps)):
        raise AssertionError(("tap order", taps))
    return taps


class Result(NamedTuple):
    backend: str
    commands: int
    hit_rank: int | None
    hit_tick: int | None
    empty_tick: int | None


def replay(program, word, steps, backend="auto", waits=(0, 1, 13)):
    commands = inspect_source(program, word, steps)
    row, period = seed(program, word)
    taps = locate(row, period, len(commands)+1, backend)
    windows = set()
    samples = {}
    for j, (_, tape) in enumerate(commands):
        for delay in waits:
            for which, n in enumerate((1 << j, age(j, tape))):
                t = period*n+delay
                points = [(t, t+taps[r], 1) for r in (j+1, j+2)]
                windows.update(points)
                samples[j, delay, which] = points
    windows = sorted(windows)
    mode, readings = _windows(row, windows, backend)
    measured = dict(zip(windows, readings))
    hits = []
    for j, (_, tape) in enumerate(commands):
        for delay in waits:
            a, b = [[measured[q] for q in samples[j, delay, r]] for r in (0, 1)]
            if (a == b) != (tape == "1"):
                raise AssertionError(("pair", j, delay, a, b, tape))
            if j % 4 == 0 and (a[1] == b[1]) != (tape == "1"):
                raise AssertionError(("single", j, delay, a, b, tape))
        if tape == "1":
            hits.append(j)
    if hits:
        j, = hits
        return Result(mode, len(commands), j, period*age(j, "1"), period*age(j+1, ""))
    return Result(mode, len(commands), None, None, None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for rules, word, n in [(("",), "", 0), (("",), "0", 1),
                           (("0", ""), "1", 2), (("1",), "1", 1)]:
        print(rules, repr(word), replay(Program(rules), word, n, args.backend))
