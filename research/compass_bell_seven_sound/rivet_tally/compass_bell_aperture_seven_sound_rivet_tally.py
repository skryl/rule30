"""Two physical clocks and an XOR decision on the tag program (0,1,01)."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, crossing
from research.watch_head.sentry.watch_head_sentry import tick

PROGRAM = Program(("0", "1", "01"))
WARM = (0, 1, 2, 11, 12, 13, 21)
BASE = 0x10BE7AF8


def station(n):
    if n < 0:
        raise ValueError("negative distance")
    return 533*(n+1)


def board(n, bits, tail="0"):
    if bits not in ("00", "01", "10", "11"):
        raise ValueError("expected two bits")
    z = BASE + (int(bits[0]) << 10) + (int(bits[1]) << 16)
    return Row(f"{z:046b}"[::-1], station(n)+1,
               "".join(str(c >> 8 & 1) for c in COLUMNS), tail)


def date(k):
    if k < 0:
        raise ValueError("negative command")
    if k < len(WARM):
        return WARM[k]
    j, i = divmod(k-7, 3)
    return 26+13*j+4*i


def display(x, k):
    """Bit 0 is physical site sender-1."""
    def get(j):
        return x >> (1+j) & 1

    def literal(*sites):
        return "".join(str(get(i)) for i in sites)

    def slot(occupied, site):
        return literal(site) if occupied else ""

    if k == 0:
        return literal(11, 16, 23, 17, 18)
    if k == 1:
        return literal(13, 14)+str(1-get(16))+literal(17)+slot(not get(12), 15)
    if k == 2:
        return literal(14, 17, 16)+slot(get(11), 20)
    if k == 3:
        return literal(23, 27)+slot(not get(21), 24)
    if k == 4:
        return literal(24)+slot(not get(23), 11)+slot(get(26), 12)
    if k == 5:
        return slot(get(24), 14)+slot(not get(29), 15)+literal(26)
    if k == 6:
        return slot(not get(5), 1)+literal(2)
    if (k-7) % 3 == 0:
        return literal(4)
    if (k-7) % 3 == 1:
        return slot(get(0), -1)
    return literal(1, 2)


class Observation(NamedTuple):
    highs: tuple[int, ...]
    horizontal: int | None
    vertical: int | None


class Result(NamedTuple):
    source: Observation
    receiver: Observation
    tapes: tuple[str, ...]
    controls: tuple[int, ...]
    first_packet: tuple[int, int] | None


class Clock:
    def __init__(self):
        self.highs = []
        self.history = 0
        self.horizontal = self.vertical = None

    def step(self, t, cells):
        """Bit 0 is site -11 relative to this observer."""
        self.history = ((self.history << 1) | (cells & 1)) & 31
        if self.vertical is None and t >= 4 and self.history == 4:
            self.vertical = t
        if self.horizontal is None:
            if cells >> 7 & 31 == 25:  # 10011 in increasing site order
                self.highs.append(t)
            if cells >> 8 & 15 == 4:
                if cells >> 7 & 15 != 9:
                    raise AssertionError("lost high did not have its beat marker")
                self.horizontal = t

    def result(self):
        return Observation(tuple(self.highs), self.horizontal, self.vertical)


def replay(n, bits, *, through=2200, tail="0", head=None, write=None):
    """One exact cone. The optional assignments are separate experiments."""
    if through < 0 or head not in (None, 0, 1) or write not in (None, 0, 1):
        raise ValueError("invalid time bound or pin")
    initial = board(n, bits, tail)
    s = station(n)
    lo, hi = -11-through, s+46+through
    row = int("".join(str(initial[i]) for i in range(hi, lo-1, -1)), 2)
    source, receiver = Clock(), Clock()
    controls, tapes = [], []
    first_packet = None
    for t in range(through+1):
        if t == 21 and head is not None:
            j = s+5-lo
            row ^= ((row >> j & 1) ^ head) << j
        if t == 22 and write is not None:
            j = s+6-lo
            row ^= ((row >> j & 1) ^ write) << j
        receiver.step(t, row >> (-11-lo))
        source.step(t, row >> (s-11-lo))
        if first_packet is None:
            pair = row >> (s-41-lo)
            if pair & 3 == 2:
                first_packet = (t, pair >> 1 & 65535)
        if t in (21, 22, 26):
            i = {21: 5, 22: 6, 26: 4}[t]
            controls.append(row >> (s+i-lo) & 1)
        if (not tapes or tapes[-1]) and date(len(tapes)) == t:
            tapes.append(display(row >> (s-1-lo), len(tapes)))
        row = (row << 1) ^ (row | (row >> 1))
    return Result(source.result(), receiver.result(), tuple(tapes), tuple(controls), first_packet)


def source_tapes(bits, count):
    """Independent check after the physical observations."""
    word = bits[0]+"00"+bits[1]+"1"
    if not count:
        return ()
    return tuple(w for _, w in PROGRAM.states(word, count-1))


def stages(z, retain):
    """Make the first 32 stages, then check entry to the standard Canal crossing."""
    western = sum((COLUMNS[40-i] >> 8 & 1) << i for i in range(41))
    possible = {western | z << 41}
    width = 61
    out = []
    for t in range(32):
        fixed = width-6
        low = min(possible) % (1 << fixed)
        if not all(x % (1 << fixed) == low for x in possible):
            raise AssertionError("different prefixes")
        out.append(f"⟨{fixed},{low:#x},{[x >> fixed for x in sorted(possible)]}⟩")
        c = CLOCK >> ((9+t) % 13) & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("premature hit")
        possible = {tick(x | b << width, c) % (1 << width)
                    for x in possible for b in (0, 1)}
        first = min(possible)
        changes = 0
        for x in possible:
            changes |= first ^ x
        if changes:
            width = min(width, (changes & -changes).bit_length()-1+retain)
            possible = {x % (1 << width) for x in possible}
    k, bits, endings = list(crossing())[29]
    expected = {bits | v << k for v in endings}
    if width < k+6 or not all(x % (1 << (k+6)) in expected for x in possible):
        raise AssertionError("failed to join crossing")
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="01", choices=("00", "01", "10", "11"))
    parser.add_argument("--n", type=int, default=0)
    parser.add_argument("--through", type=int, default=2200)
    parser.add_argument("--head", type=int, choices=(0, 1))
    parser.add_argument("--write", type=int, choices=(0, 1))
    parser.add_argument("--tail", default="0")
    parser.add_argument("--stages", action="store_true")
    args = parser.parse_args()
    if args.stages:
        for z, keep in ((0x9010, 3), (0x51B10, 6)):
            print(",\n".join(stages(z, keep)))
        return
    r = replay(args.n, args.bits, through=args.through, tail=args.tail,
               head=args.head, write=args.write)
    if args.head is None and args.write is None:
        assert r.tapes == source_tapes(args.bits, len(r.tapes))
    print("first commands", tuple((date(i), w) for i, w in enumerate(r.tapes[:13])))
    print("controls", r.controls, "first station", r.first_packet)
    for label, data in (("sender", r.source), ("receiver", r.receiver)):
        print(label, "highs", len(data.highs), "0010", data.horizontal, "00100", data.vertical)


if __name__ == "__main__":
    main()
