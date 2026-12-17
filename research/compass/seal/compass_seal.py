"""Recognize one history-bearing Bell row from absolute edges and one raw bit.

The comparisons and unbounded edge measurements belong to the observer.
The automaton receives the original Bell patch and evolves without edits.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.overview import compass_bell as bell
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary
from research.watch_head.pilot.watch_head_pilot import BASE, seed


def serial(p, used, tape):
    """Append the program above the consumed prefix in the terminal payload."""
    binary(used)
    z = ((bell.encode_program(p)+1) << len(used)) + int(used[::-1] or "0", 2) - 1
    return bell.launch(p, z, len(used), tape)


def check(p, word, used, tape):
    """Two monotone positions with a coincidence check before each slow read."""
    data = binary(used)+binary(tape)
    if not data.startswith(binary(word)):
        return False
    fast = len(word)
    for slow in range(len(used)):
        if slow == fast:
            return False
        if data[slow] == "1":
            block = p.program.rules[slow % p.size]
            if not data.startswith(block, fast):
                return False
            fast += len(block)
    return fast == len(data)


@dataclass(frozen=True)
class Entry:
    target: bell.Target
    word: str
    used: str
    tape: str
    pulse: bool


@dataclass(frozen=True)
class Reading:
    left: int
    right: int
    bit: bool

    def command(self):
        """Decode only this row. There is no time, table or preceding command input."""
        span = self.right-self.left-8
        old = (4-self.left-self.right)//64
        if span % 64 != 2 or old < 1:
            return None
        try:
            p, _, word = bell.readout(64*old)
            j, n = bell.split(span)
            _, payload = bell.end_data(n)
            used = bin(payload+1)[3:][::-1][:j]
            _, _, tape = bell.readout(span, p)
        except ValueError:
            return None
        if serial(p, used, tape) != span//64 or not check(p, word, used, tape):
            return None
        return Entry(p, word, used, tape, self.bit)

    def alarm(self):
        return self.bit and self.command() is not None


def measure(window, start):
    """Input covers both edges and at least 143 further sites to the right."""
    first = window.find("1")
    if first < 0 or len(window) <= 143:
        raise ValueError("missing edge")
    changes = int(window[:-143], 2) ^ int(window[143:], 2)
    if not changes:
        raise ValueError("no period disagreement")
    last = len(window)-143-(changes & -changes).bit_length()
    return Reading(start+first, start+last, window[last+3] == "1")


@lru_cache(maxsize=128)
def gate(phase, backend="auto"):
    """A native light cone for the 26-tick periodic upper ray."""
    mode, (value,) = sample(BASE, [(phase, phase+9, 1)], backend)
    return mode, value == "1"


def replay(p, word, ticks, *, full=False, backend="auto"):
    """Measure arbitrary requested ticks. Reduced mode uses both edge laws."""
    ticks = list(ticks)
    if not ticks or ticks[0] < 0 or ticks != sorted(ticks):
        raise ValueError("supply a nonempty, nondecreasing list of nonnegative ticks")
    s = serial(p, "", word)
    if full:
        x = seed(s, backend)
        b = 64*s+6+ticks[-1]
        mode, rows = sample(x, [(t, -b, 2*b+144) for t in ticks], backend)
        return mode, [measure(row, -b) for row in rows]
    data = []
    for t in ticks:
        mode, high = gate((32*s+1+t) % 26, backend)
        data.append(Reading(-64*s-2-t, 6+t, high))
    return mode, data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="")
    parser.add_argument("--mark", type=int, default=0)
    parser.add_argument("--word", default="")
    parser.add_argument("--full", action="store_true", help="build and sample the entire patch")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("ticks", nargs="*", type=int, default=[0, 1, 2, 97])
    args = parser.parse_args()
    target = bell.Target(Program(tuple(args.rules.split(","))), args.mark)
    device, readings = replay(target, args.word, args.ticks, full=args.full, backend=args.backend)
    print(device, "full windows" if args.full else "period and edge laws")
    for tick, y in zip(args.ticks, readings, strict=True):
        print(tick, y, "alarm", y.alarm(), y.command())
