"""Replay a Rule 30 receiver whose encounter depends on selector cells."""

import argparse
from dataclasses import dataclass
from itertools import product

from research.general.packets.relay import evolve, packed


@dataclass(frozen=True)
class Selector:
    """Data cells are C, A, followed by one or more 24-spaced selector bits."""

    c: int
    a: int
    bits: str
    delay: int = 3
    fixed: bool = False

    def __post_init__(self):
        if self.c not in (0, 1) or self.a not in (0, 1) or set(self.bits) - {"0", "1"}:
            raise ValueError("inputs must be binary")
        if self.delay < 1:
            raise ValueError("choose a delay of at least one")
        if self.fixed and (self.delay < 3 or len(self.bits) != 1):
            raise ValueError("the common readout needs one selector and delay at least three")

    @property
    def j(self):
        return -48*self.delay - 30

    @property
    def end(self):
        return 32*self.delay + 20 + 16*len(self.bits)

    def seed(self):
        """Set each bit directly, without computing which one will be read."""
        end = 90 if self.fixed else 24*len(self.bits) + 4
        cells = [int(i % 4 != 3) for i in range(self.j, end+1)]
        cells[0], cells[6] = self.c, self.a
        for i, bit in enumerate(self.bits + "0"):
            cells[24*i - self.j] = int(bit)
        return packed("".join(map(str, cells)))


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    kind: str
    raw: str


def replay(layout, flip=False):
    """Sample each potential encounter. Only the measured cells classify it."""
    x = layout.seed()
    seen = False
    for t in range(0, layout.end+1, 4):
        if t % 16 == 0 and not seen:
            word = format(x & 2047, "011b")[::-1]
            seen = int(word[6]) != layout.a
            yield Event(t, layout.j + t, "read" if seen else "source", word)
        if t % 16 == 4:
            if flip and t == 4:
                x ^= 1
            yield Event(t, layout.j + t, "result" if seen else "write", format(x & 31, "05b")[::-1])
            if seen:
                if layout.fixed:
                    x = evolve(x, layout.end - t)
                    yield Event(layout.end, layout.j + layout.end, "common", str(x & 1))
                return
        x = evolve(x, 4)
    raise AssertionError("the receiver did not arrive by the sentinel")


def check(layout, flip=False):
    events = list(replay(layout, flip))
    k = (layout.bits + "0").index("0")
    t = 32*layout.delay + 16 + 16*k
    mode = layout.c
    for event in events:
        a = layout.a
        if event.kind == "source":
            assert event.tick < t and event.raw == f"{mode}01110{a}1101"
        elif event.kind == "write":
            mode ^= (1 ^ a) ^ int(flip and event.tick == 4)
            assert event.raw == f"{mode}110{a}"
        elif event.kind == "read":
            assert event.tick == t and event.raw == f"{mode}01110{1 ^ a}1101"
        elif event.kind == "result":
            assert event.tick == t+4 and event.raw == f"{mode ^ a}110{1 ^ a}"
        else:
            target = layout.c ^ 1 ^ (int(layout.bits) & (1 ^ a)) ^ int(flip)
            assert event.tick == layout.end and event.raw == str(target)


def computed(u, v, flip=False):
    """Two adjacent raw inputs select a path by their tick-11 result."""
    if u not in (0, 1) or v not in (0, 1):
        raise ValueError("binary inputs required")
    raw = 0x86f9825e76c50ec50ec50ec50ec03 | (u << 95) | (v << 96)
    row = evolve(raw, 11)
    yield Event(11, 11, "select", str(row >> 78 & 1))
    if flip:
        row ^= 1 << 78
    if not flip:
        for offset in range(0, 65, 16):
            data = evolve(row, offset)
            word = format(data & 2047, "011b")[::-1]
            arrived = word[6] == "1"
            yield Event(11+offset, -67+offset, "read" if arrived else "source", word)
            out = format(evolve(data, 4) & 31, "05b")[::-1]
            yield Event(15+offset, -63+offset, "result" if arrived else "write", out)
            if arrived:
                break
    yield Event(286, 208, "common", str(evolve(row, 275) & 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ca", help="source inputs C and A")
    parser.add_argument("bits", nargs="?", default="", help="selector word, read from left to right")
    parser.add_argument("--delay", type=int, default=3, help="base delay, at least one")
    parser.add_argument("--computed", action="store_true", help="use adjacent raw inputs U and V to compute the selector")
    parser.add_argument("--fixed", action="store_true", help="one selector and a fixed final sample")
    parser.add_argument("--flip", action="store_true", help="diagnostic flip of only the first written low bit")
    parser.add_argument("--verify", action="store_true", help="check all 8 fixed-read inputs")
    args = parser.parse_args()
    if len(args.ca) != 2 or set(args.ca) - {"0", "1"}:
        parser.error("first argument must be two bits CA")
    try:
        if args.computed:
            if args.bits or args.fixed or args.verify or args.delay != 3:
                parser.error("use --computed with two raw input bits and optional --flip")
            for e in computed(*map(int, args.ca), args.flip):
                print(f"{e.tick:4} {e.site:8}  {e.kind:6}  {e.raw}")
            raise SystemExit(0)
        spec = Selector(*map(int, args.ca), args.bits, args.delay, args.fixed)
        check(spec, args.flip)
        if args.verify:
            for c, a, s, flip in product((0, 1), repeat=4):
                check(Selector(c, a, str(s), max(3, args.delay), True), flip)
        print("tick     site  event   cells")
        for e in replay(spec, args.flip):
            print(f"{e.tick:4} {e.site:8}  {e.kind:6}  {e.raw}")
    except ValueError as err:
        parser.error(str(err))
