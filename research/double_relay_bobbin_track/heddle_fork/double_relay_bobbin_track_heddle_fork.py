"""Three successive stationary commands with two independent causal pins."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.double_relay_bobbin_track.heddle_hold.double_relay_bobbin_track_heddle_hold import _invariant
from research.double_relay_bobbin_track.heddle_ripple.double_relay_bobbin_track_heddle_ripple import Trace, confirm, GUARD
from research.flare.first.flare_first import packed, step
from research.general.rule30.rule30 import binary

SITES = (344, 429, 470, 565, 710, 744)
TURNS = (123, 189, 229)
BASE = 0x219F70997A | (1 << 300)
CLOSED = frozenset(_invariant(False)[0])


def board(digits, east="", right="0"):
    """Six changeable sites. The finite installation ends at site 2807."""
    if len(binary(digits)) != 6:
        raise ValueError("six binary digits required")
    z = BASE + sum(int(b) << i for b, i in zip(digits, SITES))
    return install(packed(z >> 2, 2806) + east, right)


def program(digits):
    """List the active commands and select a firing turn, if any."""
    if len(binary(digits)) != 6:
        raise ValueError("six binary digits required")
    active = []
    for j, n in enumerate(TURNS):
        d = digits[2*j:2*j+2]
        active.append((n, d))
        if d == "10":
            return active, None
        if d != "01":
            return active, n
    return active, None


@dataclass(frozen=True)
class Film:
    trace: Trace
    left: str
    right: str
    words: tuple[int, ...]

    def pins(self, n):
        """Raw, active-low cancel and send controls."""
        return self.left[11*n-3] + self.right[11*n-2]


def film(row, ticks=2880, edits=None):
    """Full backward cone, with optional writes at specified (tick, site) pairs."""
    edits = {} if edits is None else edits
    if ticks < 0 or any(not 0 <= t <= ticks or j not in (22, 31) or b not in (0, 1)
                        for (t, j), b in edits.items()):
        raise ValueError("invalid horizon or intervention")
    z = sum(row[j] << (j + ticks) for j in range(-ticks, ticks + 36))
    columns = {j: [] for j in (2, 17, 22, 31)}
    words = []
    pending = {}
    for (t, j), b in edits.items():
        pending.setdefault(t, []).append((j, b))
    for t in range(ticks + 1):
        shift = ticks - t
        for j, b in pending.get(t, ()):
            if (z >> (shift + j) & 1) != b:
                z ^= 1 << (shift + j)
        word = z >> shift
        for j, column in columns.items():
            column.append(str(word >> j & 1))
        if t % 11 == 0:
            words.append(word % 2**36)
        z = step(z)
    s = {j: "".join(col) for j, col in columns.items()}
    return Film(Trace(s[2], s[17], tuple(z % 2**17 for z in words)),
                s[31], s[22], tuple(words))


def steer(n, pins):
    """Only diagnostic edits. The original trajectory supplies the two highs."""
    if n not in TURNS or len(binary(pins)) != 2:
        raise ValueError("expected a command turn and two pin values")
    return {(11*n-3+dt, j): 0 for dt, j in enumerate((31, 22)) if pins[dt] == "0"}


def check(digits, east="", right="0", *, interventions=True):
    row = board(digits, east, right)
    natural = film(row)
    active, first = program(digits)
    confirm(natural.trace, first)
    if first is None and natural.words[252] not in CLOSED:
        raise AssertionError("negative branch did not reach the low invariant")
    changes = {}
    for n, d in active:
        expected = "01" if d == "10" else "11" if d == "01" else "10"
        fired = d[0] == d[1]
        if natural.pins(n) != expected or natural.trace.read(n) != ("11" if fired else "10"):
            raise AssertionError(("wire", digits, n))
        if natural.trace.windows[n] != GUARD or (natural.words[n+1] >> 14 & 1) != fired:
            raise AssertionError(("contact", digits, n))
        if interventions and d == "01":
            for pins in ("00", "01", "10", "11"):
                actual = film(row, edits=steer(n, pins))
                target = first if pins == "11" else None if pins == "01" else n
                confirm(actual.trace, target)
                if actual.pins(n) != pins:
                    raise AssertionError("corrupted second control")
                if actual.trace.column[:11*n+3] != natural.trace.column[:11*n+3]:
                    raise AssertionError("column prefix changed")
                if pins == "01" and actual.words[n+13] not in CLOSED:
                    raise AssertionError("suppression did not persist")
                changes[n, pins] = actual.trace.reports[:1]
    return natural, changes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("digits", nargs="?", default="010100")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    words = map("".join, product("01", repeat=6)) if args.all else (args.digits,)
    totals = {}
    tests = 0
    for digits in words:
        natural, changes = check(digits)
        i = natural.trace.reports[:1]
        totals[i] = totals.get(i, 0) + 1
        tests += len(changes)
        if not args.all:
            print("word", digits, "first hit", i or "silent")
            for n, d in program(digits)[0]:
                print("turn", n, "command", d, "pins", natural.pins(n),
                      "site 17", natural.trace.read(n))
                for pins in ("11", "01", "10", "00"):
                    if (n, pins) in changes:
                        print("  forced", pins, "first hit", changes[n, pins] or "silent")
    print("first-hit counts", totals, "control settings checked", tests)


if __name__ == "__main__":
    main()
