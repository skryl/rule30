"""Independent checks of the marked-stream recoding and nested Rule 30 strips.

The exact compiled schedule requires extremely long runs. These tests replay
the compiled source and dates, plus shorter physical ranks and receiver cones.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.copper.dart.copper_dart import advance, walk
from research.copper_guard.march.copper_guard_march import replay
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program, binary, words


FLAG = "00010110"
SHORT = {"0": "0000", "1": "1000", "*": "0110"}
LONG = {"0": "00101010", "1": "11101010", "*": FLAG}


def spell(w, code=LONG):
    return "".join(code[b] for b in w)


def compile_table(p, mark):
    if not 0 <= mark < len(p.rules):
        raise ValueError("invalid marked slot")
    out = [""] * (8*len(p.rules))
    for j, word in enumerate(p.rules):
        out[8*j+1] = FLAG if j == mark else spell(word)
        out[8*j+3] = out[8*j+5] = FLAG
    return Program(tuple(out))


def siren(p, mark):
    out = [""] * (4*len(p.rules))
    for j, word in enumerate(p.rules):
        out[4*j] = "0110" if j == mark else spell(word, SHORT)
        out[4*j+1] = out[4*j+2] = "0110"
    return Program(tuple(out))


@dataclass(frozen=True)
class Trial:
    first: int | None
    successful: tuple
    stamps: tuple
    raw: str


def source(p, mark, w, count):
    """Compare ordinary source, Siren and Prism for count candidate blocks."""
    if count < 0:
        raise ValueError("negative number of blocks")
    q = compile_table(p, mark)
    seed = spell(binary(w))
    rows = list(q.states(seed, 8*count))
    original = list(siren(p, mark).states(spell(w, SHORT), 4*count))
    first = next((j for j, (s, y) in enumerate(p.states(w, count))
                  if s == mark and y.startswith("1") and j < count), None)
    called, dates, due = [], [], set()
    half = (sum(map(len, q.rules))+1)//2
    period = 1 << (half.bit_length()+half)
    u = w
    for j in range(count):
        slot = j % len(p.rules)
        now = rows[min(8*j, len(rows)-1)]
        then = original[min(4*j, len(original)-1)]
        if (now[1], then[1]) != (spell(u), spell(u, SHORT)):
            raise AssertionError("macro state mismatch")
        if u and (now[0], then[0]) != (8*slot, 4*slot):
            raise AssertionError("phase mismatch")
        if ("*" in u) != (first is not None and first < j):
            raise AssertionError("wrong mark onset")
        k = 8*j+4
        tape = rows[min(k, len(rows)-1)][1]
        b = (tape+"1")[0]
        if (b == "0") != u.startswith("*") or (b == "0") != tape.startswith("0110"):
            raise AssertionError("false or dropped scheduled report")
        if j in due and b != "0":
            raise AssertionError("lost regenerated marker")
        tick = period * (age(k, tape)-age(0, seed))
        if tick <= (dates[-1] if dates else 0):
            raise AssertionError("non-increasing calendar")
        dates.append(tick)
        if u.startswith("*"):
            called.append(j)
            due.update((j+len(u), j+len(u)+1))
            if (tape != "0110"+spell(u[1:])+FLAG or
                    rows[k+2][1] != "10"+spell(u[1:])+FLAG*2):
                raise AssertionError("marker did not generate both copies")
            u = u[1:]+"**"
        elif u:
            u = u[1:] + (("*" if slot == mark else p.rules[slot]) if u[0] == "1" else "")
    raw = "".join((y+"1")[0] for _, y in rows[:-1])
    return Trial(first, tuple(called), tuple(dates), raw)


def exhaustive():
    n = 0
    for m in (1, 2):
        for rules in product(words(2), repeat=m):
            for mark in range(m):
                for w in words(3):
                    source(Program(rules), mark, w, 12)
                    n += 1
    return n


def reduced(w, history, native=None, receiver=False):
    """Install calibrated ranks of a one-high header in increasing order.

    The trial tapes are short synthetic probes of the phase law. Only
    the separate source replay above uses the full marked program.
    """
    if len(history) > 10 or len(w) > 3 or any(len(v) > 2 for v in history):
        raise ValueError("use short tapes and at most ten contacts")
    initial = age(0, binary(w))
    x = 1 << 127
    bias = 0
    probes = []
    for j, tape in enumerate(history):
        flip, = advance([x], 2 << j, native)
        rank = (flip ^ x).bit_length()-1
        if rank < 0 or (probes and rank >= probes[-1][0]):
            raise AssertionError("strip too short or reversed ranks")
        if not (walk(x, bias+(1 << j)) >> rank & 1):
            bias += 2 << j
        start, = advance([x], bias+initial, native)
        if probes:
            r, old, _ = probes[-1]
            if start >> r != old >> r:
                raise AssertionError("later calibration disturbed earlier suffix")
        probes.append((rank, start, binary(tape)))
    if not probes:
        return ""
    final = probes[-1][1]
    result = ""
    for j, (rank, seed, tape) in enumerate(probes):
        ticks = age(j, tape)-initial
        if ticks < 0:
            raise ValueError("probe is before initial age")
        u, v = advance([seed, final], ticks, native) if ticks else (seed, final)
        if u >> rank != v >> rank:
            raise AssertionError("earlier movie lost after extension")
        bit = (v >> rank) & 1
        if bit != int((tape+"1")[0]):
            raise AssertionError("contact polarity error")
        result += str(bit)
        if receiver and j+1 == len(probes):
            for edit in (False, True):
                replay(v >> rank, lead=32, links=1, edit=edit)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    print("marked programs and inputs", exhaustive())
    for v in words(2):
        sequence = ["01", "10", "1", "", "00", "11", "1", "0", v]
        print("shortened strip", repr(v), reduced("", sequence, args.native, True))
