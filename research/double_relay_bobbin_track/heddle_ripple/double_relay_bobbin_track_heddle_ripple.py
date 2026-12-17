"""A two-reading stationary Rule 30 contact, its NAND installation and one veto."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.double_relay_bobbin_track.heddle_hold.double_relay_bobbin_track_heddle_hold import LOW, HIGH, BRIDGE, WEST, occurrences
from research.double_relay_bobbin_track.heddle_priority.double_relay_bobbin_track_heddle_priority import board, TURNS
from research.flare.first.flare_first import packed, step


GUARD = 0x997A
LAUNCH = 0x597A
CONTACTS = tuple(i - 2 for i in TURNS)


def adjacent(a, b, east="", right="0"):
    """Raw independent inputs at sites 17 and 18. The free suffix begins at 47."""
    if not {a, b} <= {0, 1}:
        raise ValueError("two bits required")
    word = 0x2018997A + (a << 17) + (b << 18)
    return install(packed(word >> 2, 45) + east, right)


@dataclass(frozen=True)
class Trace:
    column: str
    receiver: str
    windows: tuple[int, ...]

    @property
    def reports(self):
        return occurrences(self.column, "1011")

    def read(self, turn):
        """Return the two actual site-17 observations."""
        t = 11 * turn
        if turn < 0 or t + 8 >= len(self.receiver):
            raise ValueError("incomplete visit")
        return self.receiver[t + 2] + self.receiver[t + 8]

    def first(self):
        """Read both operands through the first exit and check each guard."""
        for n in range((len(self.column) - 1) // 11):
            if self.windows[n] != GUARD:
                raise AssertionError(("waiting", n, self.windows[n]))
            fired = self.read(n) != "10"
            z = self.windows[n+1]
            if fired:
                if z % 2**15 != LAUNCH:
                    raise AssertionError(("launch", n, z))
                return n
            if z != GUARD:
                raise AssertionError(("changed guard", n, z))
        return None


def replay(row, ticks, edits=None):
    """Exact space-time cone through site 17. Optional writes affect only site 17."""
    edits = {} if edits is None else edits
    if ticks < 0 or any(t < 0 or t > ticks or b not in (0, 1) for t, b in edits.items()):
        raise ValueError("bad horizon or edit")
    z = sum(row[j] << (j + ticks) for j in range(-ticks, ticks + 18))
    column, receiver, windows = [], [], []
    for t in range(ticks + 1):
        shift = ticks - t
        if t in edits and ((z >> (shift + 17)) & 1) != edits[t]:
            z ^= 1 << (shift + 17)
        word = z >> shift
        column.append(str(word >> 2 & 1))
        receiver.append(str(word >> 17 & 1))
        if t % 11 == 0:
            windows.append(word % 2**17)
        z = step(z)
    return Trace("".join(column), "".join(receiver), tuple(windows))


def confirm(trace, first):
    """Check every site-2 tick and overlapping alarm, including both seams."""
    ticks = len(trace.column) - 1
    if trace.first() != first:
        raise AssertionError("wrong first contact")
    repeats = ticks // 11 + 1
    if first is None:
        expected = LOW * repeats
        reports = ()
    else:
        expected = LOW * (first + 2) + BRIDGE + HIGH * repeats
        reports = tuple(range(11 * (first + 3), ticks - 2, 11))
    if trace.column != expected[:ticks+1] or trace.reports != reports:
        raise AssertionError("unexpected column or detector")


def check_priority(v, east="", right="0", ticks=3003):
    """Compare the original run and a single lost late input."""
    if ticks < 11 * (CONTACTS[-1] + 4) + 3:
        raise ValueError("last delivery outside horizon")
    x = board(v, east, right)
    index = v.find("0")
    n = CONTACTS[index] if index >= 0 else None
    natural = replay(x, ticks)
    confirm(natural, n)
    for i, k in enumerate(CONTACTS):
        if n is not None and k > n:
            break
        if natural.read(k) != ("10" if v[i] == "1" else "11"):
            raise AssertionError(("transport", i))
    if n is None:
        return natural, None
    t = 11 * n + 8
    forced = replay(x, ticks, {t: 0})
    confirm(forced, n + 1)
    if natural.receiver[:t] != forced.receiver[:t] or natural.receiver[t] != "1":
        raise AssertionError("incorrect intervention")
    if forced.read(n) != "10" or forced.read(n+1) != ("00" if index < 2 else "11"):
        raise AssertionError("missing retry")
    return natural, forced


def prefixes():
    """All width-18 paths, allowing both eastern neighbors at every tick."""
    out = {}
    for a, b in product((0, 1), repeat=2):
        states = {GUARD, GUARD + (1 << 17)}
        for t in range(11):
            if t in (2, 8):
                bit = a if t == 2 else b
                states = {z % 2**17 + (bit << 17) for z in states}
            if {z >> 2 & 1 for z in states} != {int(LOW[t])}:
                raise AssertionError(("early report", a, b, t))
            states = {step(WEST[t] + (z << 1) + (east << 19)) % 2**18
                      for z in states for east in (0, 1)}
        mask, wanted = (17, GUARD) if (a, b) == (1, 0) else (15, LAUNCH)
        if {z % 2**mask for z in states} != {wanted}:
            raise AssertionError(("unclassified", a, b))
        out[a, b] = len(states)
    return out


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("digits", nargs="?", default="1110")
    p.add_argument("--all", action="store_true")
    args = p.parse_args()
    print("reachable prefix counts", prefixes())
    for a, b in product((0, 1), repeat=2):
        tr = replay(adjacent(a, b), 110)
        confirm(tr, None if a and b else 0)
        print("NAND", a, b, "input", tr.read(0), "hits", tr.reports[:3])
    words = map("".join, product("01", repeat=4)) if args.all else (args.digits,)
    for v in words:
        raw, missed = check_priority(v)
        if missed is None:
            print(v, "silent")
        else:
            n = raw.first()
            print(v, "turn", n, "raw", raw.read(n), "first", raw.reports[0],
                  "edited", missed.read(n), "retry", missed.read(n+1),
                  "first after edit", missed.reports[0])


if __name__ == "__main__":
    main()
