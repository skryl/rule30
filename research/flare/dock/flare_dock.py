"""Recover the whole restricted (empty, 01) tape on a docked Flare orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import count

from research.flare.intercept.flare_intercept import PERIOD, START, STEP, clocks, encode as bare, inputs
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def encode(word):
    source = bare(word)
    data = "".join(str(source[source.start+i]) for i in range(102))
    return Row(data + "00001101", source.start, source.left, "0")


@dataclass(frozen=True)
class Reading:
    port: int
    head: int
    phase: int
    rank: int
    tape: str


def locate(sense):
    """First departure from the protected profile."""
    for k in count():
        b, ahead = sense(21+STEP*k)
        if b or not ahead:
            return k, b


def decode(sense, port):
    """Read one command row. No input, command number or previous tape."""
    b, _ = sense(port)
    phase = int(port % 572 == 21)
    k, active = locate(sense)
    if not active:
        tape = ("01"*(k//4))[phase:]
    elif b:
        tape = "1"*(k % 2) + "01"*(k//2)
    else:
        distance = (port-START)//STEP
        m = (k+distance)//4
        i = distance//2
        tape = ("01"*(m-i))[distance % 2:] + "0" + "01"*i
    return Reading(port, b ^ phase, phase, k, tape)


def move(sense, port):
    """Only these two read-only taps affect the path."""
    b, ahead = sense(port)
    return port + (-STEP if b or not ahead else STEP)


def observe(row, budget, backend="auto"):
    """Take a finite film for replay. A missing spatial marker raises KeyError."""
    queries = [(PERIOD*j+lag, START+STEP*r+107*lag, 1)
               for j in range(budget) for lag in (0, 1)
               for r in range(budget+1)]
    name, cells = sample(row, queries, backend)
    film = dict(zip(queries, map(int, cells)))
    port, readings = START, []
    for j in range(budget):
        t = PERIOD*j

        def sense(p):
            return film[t, p, 1], film[t+1, p+107, 1]

        reading = decode(sense, port)
        readings.append(reading)
        if not reading.tape:
            break
        port = move(sense, port)
    return name, readings


def replay(word, backend="auto"):
    row = encode(word)
    budget = 4*(len(word)//2)+8
    name, states = observe(row, budget, backend)
    flags = clocks(row, PERIOD*budget, backend)
    # Independently simulate the cyclic tag system for comparison.
    tape = word
    for j, s in enumerate(states):
        if (s.phase, s.tape) != (j % 2, tape):
            raise AssertionError((j, s, tape))
        if not tape:
            if s.port != 21 or flags != (PERIOD*j+39, PERIOD*j+40):
                raise AssertionError((j, s, flags))
            break
        if int(tape[0]) != s.head:
            raise AssertionError((j, s, tape[0]))
        tape = tape[1:] + ("01" if j % 2 and s.head else "")
    else:
        if flags != (None, None) or tape != word or states[-1].port != row.start-STEP:
            raise AssertionError((flags, states[-1]))
    return name, states, flags


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("m", type=int, nargs="?", default=3)
    for w in inputs(args.parse_args().m):
        engine, history, alarms = replay(w)
        print(w, engine, "first 00 and 0011", alarms)
        for i, entry in enumerate(history):
            print(i, entry)
