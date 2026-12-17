"""Uninterrupted Rule 30 replays of the recurring receiver and calibrated queue.

The compact replay checks the lower storage orbit and false positives.
Its two-cell header contains no cyclic tag program. Use schedule() to
inspect the exact (usually enormous) ages of compiled commands.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Board, body, evolve, launch
from research.compass.siren.compass_siren import FLAG, Target, encode, trace
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch.program.watch_program import WALL


LEFT = "".join(map(str, WALL))
SMALL = Board(0)
DELAY = 0xF78E3396D6EC5672


def spacer(value, width):
    """Encode sites 2..width from an even integer with site 1 at bit 0."""
    if value < 0 or value % 2 or width < max(1, value.bit_length()):
        raise ValueError("need a low first bit and space for the word")
    return f"{value:0{width}b}"[::-1][1:]


@dataclass(frozen=True)
class Signal:
    pop: int
    packets: int
    tap: int
    end: int
    age: int
    strobes: int
    low: bool


def schedule(p, word, steps):
    """Compute command ages algebraically without attempting a physical run."""
    d, origin = len(word), launch(0, encode(word))
    for e in trace(p, word, steps):
        if not e.tape:
            break
        k = 12*d+4
        end = launch(3*(e.pop+1), e.tape[1:]+e.appendant)
        age = ((end >> k)+1) << k
        low = not ((age >> k) & 1)
        if (k != 3*(e.pop+len(e.tape))+4 or low != (e.appendant == FLAG)
                or age != (body(e.appendant)//16+1) << k):
            raise AssertionError("bad packet calculation")
        if low and (age != 2496*4096**d or 2495*(1 << k) > 16*(age-origin)):
            raise AssertionError("bad geometric age")
        yield Signal(e.pop, d, k, end, age, age-origin, low)
        d += len(e.appendant)//4


@dataclass(frozen=True)
class Installation:
    panel: Board
    offset: int
    age: int
    cut: int
    row: Row

    def ray(self, k):
        """Rightmost change in the mounted row after a doubled strobe."""
        if k < 0:
            raise ValueError("negative tap")
        t = self.panel.P << k
        lo = -2*t-160
        x = int(cone(self.row, lo, self.row.start+len(self.row.data))[::-1], 2)
        delta = evolve(x, t) ^ x
        if not delta:
            raise AssertionError("no doubled-strobe discrepancy")
        return lo+delta.bit_length()-1

    def suffix(self, ray, tick=0):
        x = int(cone(self.row, ray, self.row.start+len(self.row.data))[::-1], 2)
        return evolve(x, tick)

    def datum(self, k):
        """A finite replay for the phase-zero upper band at this tap."""
        # Any nonnegative solution of age+s = 0 mod 2**(k+1) suffices.
        return self.suffix(self.ray(k), self.panel.P*(-self.age % (2 << k)))


def setup(tape="", cut=1, space="", panel=SMALL):
    """Retain the Queue half-line. Change all lower rays to the receiver."""
    if cut < 0 or panel.width:
        raise ValueError("expected a nonnegative cut and width-zero panel")
    age = launch(0, tape)
    r = panel.distance(cut)
    offset = 2+len(binary(space))+r
    x = evolve(int(panel.header[::-1], 2) << r, 1+panel.P*age)
    bits = f"{x:0{r+len(panel.header)}b}"[::-1]
    return Installation(panel, offset, age, cut, Row("0"+space+bits, 1, LEFT))


def enable(window):
    """Guard evaluated on cells -4..7. Site 2 is omitted."""
    phase, origin, one, a, b, c, d, e = map(int, (window[i] for i in (0, 4, 5, 7, 8, 9, 10, 11)))
    return bool(not (origin or one or a) and (b or c)
                and not (phase and b and c and (d or e)))


@dataclass(frozen=True)
class Reception:
    first: int | None
    fired_input: int | None
    misses: int
    rearmed: int


def listen(m, ticks, backend="auto"):
    """The two-bit detector is measured at every physical tick in the window."""
    mode, rows = sample(m.row, ((t, -4, 12) for t in range(ticks+1)), backend)
    first = next((t for t, x in enumerate(rows) if x[4:6] == "01"), None)
    misses = rearmed = 0
    low = None
    for t, x in enumerate(rows[:first]):
        if not enable(x):
            continue
        if x[6] == "0":
            low = t
            expected = t+(6 if x[0] == "1" else 4)
            if expected <= ticks and first != expected:
                raise AssertionError(("unexplained first report", t, first))
            break
        misses += 1
        if x[0] == "0" and x[7:9] == "01" and t+10 <= ticks:
            if rows[t+4][5:9] != "0010" or rows[t+10][5:7] != "01":
                raise AssertionError(("failed recurrence", t))
            rearmed += 1
    if first is not None and low is None:
        raise AssertionError("report without preceding low")
    return mode, Reception(first, low, misses, rearmed)


@dataclass(frozen=True)
class Echo:
    ray: int
    polarity: int
    tick: int
    site: int
    previous: int
    bit: int


def echo(m, k=4, multiplier=156, backend="auto"):
    """Check a first positive clearance and its future on one mounted orbit.

    A raw low at a scheduled age does not imply the command occurred.
    """
    if k < 0 or ((multiplier-1) << k) < m.age:
        raise ValueError("the preceding clearance predates this launch")
    j = m.ray(k)
    width = m.row.start+len(m.row.data)-j
    ref = m.datum(k)
    tick = m.panel.P*((multiplier << k)-m.age)
    windows = []
    for a in range((multiplier-1) << k, (multiplier << k)+1):
        t = m.panel.P*(a-m.age)
        windows.append((t, j+t, width))
    later = (1, 9, 23)
    windows.extend((tick+r, j+tick+r, width) for r in later)
    mode, rows = sample(m.row, windows, backend)
    values = [int(bits[::-1], 2) for bits in rows]
    band, future = values[:-len(later)], values[-len(later):]
    resets = [i for i, word in enumerate(band) if (word ^ ref) < 2]
    if resets != [0, 1 << k]:
        raise AssertionError(("wrong first clearance", resets))
    if future != [evolve(band[-1], r) for r in later]:
        raise AssertionError("unexpected change on the upper half")
    prev, now = band[0] ^ ref, band[-1] ^ ref
    if now != multiplier % 2 or prev != 1-now:
        raise AssertionError("failed to recover the polarity")
    return mode, Echo(j-m.offset, ref & 1, tick, j+tick, prev, now)


def diagnostic(backend="auto"):
    """A compact moving-cell perturbation reaches a fixed site past the shield.

    The first sample uses an ordinary orbit. The second is a separate
    comparison toggling the one cell. Neither run contains a command.
    """
    m = setup(space=spacer(164, 13))
    mode, pulse = echo(m, backend=backend)
    window = [(405690, 0, 11)]
    before = sample(m.row, window, backend)[1][0]
    after = sample(m.row, window, backend, flip=(pulse.tick, pulse.site))[1][0]
    return mode, pulse, before, after


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--physical", action="store_true")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    target = Target(Program(("1", "", "", "")), 1)
    print("Source ages for a generated mark")
    for event in schedule(target, "1", 5):
        print(event)
    print("Receiver on a compact board")
    installation = setup(space=spacer(DELAY, 3080))
    print(*listen(installation, 3080, args.backend))
    if args.physical:
        print("Compact storage checks on the empty tape (no command)")
        for cut in (1, 4):
            print(*echo(setup(cut=cut, space=spacer(2, 6)), backend=args.backend))
    if args.diagnostic:
        print("Compact diagnostic at fixed site 10 after one test flip")
        print(*diagnostic(args.backend))
