"""Four moving queue samples and one stationary clock on Rule 30.

With no options, just run an ordinary two-cell installation. A string
of control bits enables separate write, read and restore diagnostics.
The final two-bit word is then assigned once after the controlled laps.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

LEFT = "".join(bit(62-i) for i in range(143))
RIGHT = "".join(bit(65+i) for i in range(143))
RULES = ("0", "01")
OFFSETS = (0, 2, 13, 14)


def rail(n):
    return 597+286*natural(n)


def install(word, n=0):
    if len(binary(word)) != 2:
        raise ValueError("use two bits")
    a, b = map(int, word)
    return Row(f"{b}{1-a}", rail(n), LEFT, RIGHT)


def observe(phase, key):
    """Clock low or high selects one of two decoders."""
    w, x, b, a = (key >> i & 1 for i in range(4))
    if not phase:
        if key in (10, 5):
            return ""
        if key in (11, 15, 3, 7):
            return f"{1-a}{b}"
        if key == 4:
            return f"{w}{x}{b}"
        if key in (0, 6):
            return str(b)
    else:
        if key == 10:
            return ""
        if key in (8, 12, 14):
            return f"{b*(1-x)}{x}"
        if key in (4, 0, 13):
            return str(1-b)
    raise ValueError("unrecognized phase and key")


@dataclass(frozen=True)
class Contact:
    tick: int
    rail: int
    phase: int
    key: int
    tape: str
    append: str


@dataclass(frozen=True)
class Reading:
    runner: str
    changes: tuple[tuple[int, int], ...]
    contacts: tuple[Contact, ...]
    empty: int | None
    first: int | None
    clock: str


def controls(word, bits, child):
    """Diagnostic changes only. These use no simulation results."""
    if child and word != "00":
        raise ValueError("the separate singleton switch implements 00")
    n = len(binary(bits))
    changes = [(286*i+d, rail(i)+d)
               for i, b in enumerate(bits) if b == "0" for d in (0, 1)]
    if child:
        changes.append((286*n+1, rail(n)+1))
    elif n:
        if word[1] == "0":
            changes.append((286*n, rail(n)))
        if word[0] == "1":
            changes.append((286*n, rail(n)+1))
    return tuple(changes)


def replay(word="01", *, bits="", child=False, backend="auto"):
    row = install(word)
    changes = controls(word, bits, child)
    if bits or child:
        row = install("01")
    n = len(bits)
    end = 1194+858*n+66
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(t, 584+t, 15) for i in range(n+5) for t in (286*i, 286*i+1)]
    windows.sort()
    runner, samples = sample(row, windows, backend, flips=changes)
    d = dict(zip(windows, samples))
    clock = "".join(d[t, 2, 1] for t in range(end+1))
    alarm = first_end(clock, "00")
    assert alarm == (None if word == "01" else 1194+858*n)
    ref = (BEAT*(end//11+1))[:end+1]
    assert clock[:alarm] == ref[:alarm]
    if alarm is not None:
        assert clock[alarm] == "0" and ref[alarm] == "1"

    events = []
    t = 0
    tape = word if not bits and not child else "01"
    assigned = set(changes)
    for j in range(2*n+9):
        s = 597+t
        phase = int(clock[t])
        assert phase == j % 2
        strip = d[t, s-13, 15]
        key = sum(int(strip[i]) << j for j, i in enumerate(OFFSETS))
        # The raw engine samples a changed row immediately before each
        # external change. Check the pending data before applying it.
        assert observe(phase, key) == tape
        if (t, s) in assigned:
            tape = tape[:-1]+str(1-int(tape[-1]))
            key ^= 4
        if (t, s+1) in assigned:
            tape = str(1-int(tape[0]))+tape[1:]
            key ^= 8
        read = observe(phase, key)
        assert read == tape
        write = RULES[phase] if read.startswith("1") else ""
        events.append(Contact(t, s, phase, key, read, write))
        if not read:
            break
        tape = tape[1:]+write
        t += 285 if phase else 1
    empty = None if events[-1].tape else events[-1].tick
    assert (empty is None) == (alarm is None)
    if empty is not None:
        assert empty < alarm
    return Reading(runner, changes, tuple(events), empty, alarm, clock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=("00", "01", "10", "11"), nargs="?", default="01")
    parser.add_argument("--bits", default="", help="diagnostic laps before final pair")
    parser.add_argument("--child", action="store_true", help="change the following singleton")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    out = replay(args.word, bits=args.bits, child=args.child, backend=args.backend)
    print(out.runner, len(out.changes), "external changes")
    for e in out.contacts:
        print(e.tick, e.rail, e.phase, e.key, e.tape or "ε", e.append or "–")
    print("first empty", out.empty, "first 00 at site 2", out.first)
