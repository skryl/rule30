"""Replay an autonomous transfer through two Rule 30 gate decoders."""
import argparse
from dataclasses import dataclass

from research.watch.load.watch_load import ROUTES
from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import FINAL, PACKETS, assemble, left_cone, physical
from research.general.watched.watched import locked, number, tick

RINSE = (5085, 3, 3)
READERS = (
    (1, 3, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 8, 12, 5, 12, 11, 7, 8, 12, 11, 12, 12, 10, 9, 5, 11, 7, 1, 4, 10, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 7, 3, 9, 11, 10, 10, 7, 11, 5, 11, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (11, 9, 12, 9, 7, 8, 11, 3, 3, 10, 6, 12, 12, 11, 11, 1, 11, 8, 8, 1, 2, 9, 7, 9, 5, 10, 1, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 10, 12, 8, 9, 7, 12, 12, 8, 12, 11, 8, 10, 8, 10, 5, 6, 10, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (11, 9, 12, 7, 8, 11, 9, 10, 10, 10, 7, 7, 9, 8, 3, 1, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (2, 12, 12, 9, 9, 5, 8, 8, 11, 12, 10, 12, 12, 5, 11, 5, 4, 1, 0, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 11, 10, 5, 12, 10, 3, 11, 8, 11, 12, 10, 11, 12, 12, 12, 7, 10, 1, 8, 1, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (12, 10, 7, 9, 11, 4, 4, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (8, 7, 12, 1, 9, 11, 12, 5, 7, 12, 11, 11, 7, 11, 9, 12, 5, 3, 1, 11, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (10, 10, 1, 10, 5, 12, 1, 10, 11, 12, 12, 9, 3, 10, 7, 5, 3, 6, 11, 12, 9, 9, 1, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (11, 5, 6, 5, 10, 3, 10, 12, 10, 10, 9, 12, 7, 10, 11, 7, 7, 7, 5, 1, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 7, 11, 5, 10, 10, 10, 12, 3, 10, 11, 12, 10, 9, 3, 8, 11, 1, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (4, 11, 3, 11, 12, 12, 11, 10, 10, 8, 9, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (11, 9, 10, 12, 7, 9, 9, 8, 12, 5, 12, 12, 7, 10, 10, 11, 12, 3, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (3, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
)
THIRD = (
    (7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (15, 18, 11, 5, 16, 17, 16, 8, 17, 10, 1, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (2, 16, 12, 16, 19, 19, 14, 16, 8, 1, 14, 1, 4, 11, 1, 0, 11, 11, 1, 8, 7, 6, 19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (17, 17, 8, 14, 7, 19, 16, 8, 13, 8, 1, 10, 1, 11, 9, 12, 11, 1, 13, 5, 8, 3, 8, 7, 10, 13, 1, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 18, 17, 15, 16, 18, 12, 18, 16, 14, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (6, 1, 11, 18, 13, 18, 16, 19, 10, 3, 8, 1, 4, 3, 9, 12, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (15, 15, 15, 11, 15, 10, 6, 11, 13, 9, 13, 1, 15, 7, 5, 8, 5, 4, 9, 12, 5, 7, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (3, 10, 18, 18, 13, 18, 19, 12, 18, 11, 12, 5, 7, 10, 6, 3, 0, 1, 5, 9, 7, 7, 3, 7, 4, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (8, 13, 11, 9, 1, 13, 15, 14, 15, 5, 13, 10, 1, 4, 8, 3, 5, 10, 3, 2, 10, 10, 1, 0, 3, 5, 5, 13, 8, 7, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (15, 15, 15, 11, 15, 10, 6, 11, 13, 9, 13, 1, 15, 7, 5, 8, 5, 4, 9, 12, 5, 7, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (6, 1, 11, 18, 13, 18, 16, 19, 10, 3, 8, 7, 3, 3, 12, 12, 9, 11, 17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 18, 17, 15, 16, 17, 9, 18, 16, 8, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (17, 17, 8, 14, 7, 19, 16, 8, 13, 8, 1, 10, 1, 11, 9, 12, 11, 1, 13, 5, 8, 3, 8, 7, 10, 13, 1, 13, 3, 3),
    (2, 10, 19, 10, 5, 18, 19, 19, 16, 3, 2, 3, 3, 1, 2, 4, 7, 5, 1, 2, 5, 4, 7, 7, 5, 7, 11, 3, 10, 8, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (15, 11, 18, 19, 19, 16, 18, 18, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
)


def setup(a, b):
    """Site 2 receives a XOR b and site 10 receives NOT a."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two one-bit inputs")
    return RINSE + assemble(f"{int(a)}{int(b)}-", ROUTES[6])


def action(g, c=None):
    """Use both slots, or use the first slot with a new literal c."""
    if not 0 <= g < 16:
        raise ValueError("expected a four-bit operation")
    if c is None:
        return PACKETS["-"] + READERS[g]
    if c not in (0, 1):
        raise ValueError("expected one fresh bit")
    return assemble(f"{int(c)}-", THIRD[g])


def program(g, a, b, c=None, tail=FINAL):
    return setup(a, b) + action(g, c) + tuple(tail)


@dataclass(frozen=True)
class Run:
    first: int | None
    stable: int | None
    snapshots: dict


def replay(g, a, b, c=None, word=0):
    """Run one physical cone, checking each tick against the command model."""
    if word < 0:
        raise ValueError("negative word")
    commands = program(g, a, b, c)
    pulses = plan(commands)
    q, r = a ^ b, 1 - a
    result = (g >> (q + 2 * (r if c is None else c))) & 1
    end = len(pulses) - len(plan(FINAL))
    assert end == (6000 if c is None else 6200 if g in (3, 6) else 6100)
    horizon = end + 1 if result else len(pulses)
    snapshots = {}
    x = word << 1
    for t, row in enumerate(physical(commands, word, horizon)):
        pulse = pulses[t] if t < len(pulses) else 0
        assert row >> 5 == ((x << 1) | pulse)
        if t in (5094, 5194, 5294, 5394, 5600, 5700, 5800, end):
            w = row >> 7
            snapshots[t] = w
            if t == 5094:
                assert (row & 1) == a and (w & 1) == 1
            elif t == 5194:
                assert (row & 1) == b and (w & 1) == r
            elif t == 5600:
                assert (w & 1) == q and (w >> 8 & 1) == r
                if c is not None:
                    assert (row & 1) == c
            elif t == 5700 and c is None:
                assert x % (1 << 36) == 0xaaaaaaaa4
                assert (x >> 63 & 1) == q and (x >> 99 & 1) == r
            elif t == 5700:
                assert (w & 1) == 1 - (q & c)
            elif t == 5800 and c is not None:
                assert x % (1 << 34) == 0x2aaaaaaa4
                assert (x >> 202 & 1) == q and (x >> 241 & 1) == r
                assert (x >> 85 & 1) == 1 - (q & c)
            elif t == end:
                assert not (x & 1) and locked(w) and (w & 1) == result
                if c is None:
                    assert (w >> 8 & 1) == r
        if (row >> 5) & 3 == 2:
            assert result and t == end + 1
            return Run(t, None, snapshots)
        if t == len(pulses):
            assert not result and (x & 8191) in STABLE
            return Run(None, t, snapshots)
        x = tick(pulse, x)
    raise AssertionError("missing expected report")


DRIVE = PACKETS["-"] + (10, 10, 7, 6, 9, 8, 8, 9, 12, 11, 7, 8, 9, 11, 3, 2, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3)


def diagnostic(a, b, word=0):
    """Read q and r as q AND NOT r, then check both single-cell edits."""
    if word < 0:
        raise ValueError("negative word")
    commands = setup(a, b) + DRIVE + FINAL
    pulses = plan(commands)
    horizon = len(pulses)
    left = left_cone(commands, horizon + 1)
    row = int(left.translate(bytes.maketrans(b"\0\1", b"01")), 2)
    row |= word << (horizon + 2)
    for _ in range(5600):
        assert (row >> horizon) & 3 != 2
        row = (row << 1) ^ (row | (row >> 1))
    assert (row >> (horizon + 2) & 1) == (a ^ b)
    assert (row >> (horizon + 10) & 1) == 1 - a

    def inspect(site):
        current = row if site is None else row ^ (1 << (horizon + site))
        q = current >> (horizon + 2) & 1
        r = current >> (horizon + 10) & 1
        expected = q & (1 - r)
        x = current >> (horizon + 1)
        for t in range(5600, horizon + 1):
            c = pulses[t] if t < horizon else 0
            assert current >> horizon == ((x << 1) | c)
            if t == 6000:
                assert locked(x >> 1) and x & 3 == 2 * expected
            if current >> horizon & 3 == 2:
                assert expected and t == 6001
                return t
            if t == horizon:
                assert not expected and (x & 8191) in STABLE
                return None
            current = (current << 1) ^ (current | (current >> 1))
            x = tick(c, x)

    return tuple(inspect(site) for site in (None, 2, 10))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gate", type=number)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("c", type=int, nargs="?")
    parser.add_argument("--word", type=number, default=0)
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    if args.diagnostic:
        if args.gate != 2 or args.c is not None:
            parser.error("the diagnostic uses gate 2 with two operands")
        for site, first in zip(("unchanged", "flip site 2", "flip site 10"),
                               diagnostic(args.a, args.b, args.word)):
            print(site, "first report at 6001" if first else "permanent silence")
        return
    run = replay(args.gate, args.a, args.b, args.c, args.word)
    print("tick | site 2 | site 10 | right word length")
    for t, w in run.snapshots.items():
        print(f"{t:4d} | {w & 1:6d} | {w >> 8 & 1:7d} | {w.bit_length():17d}")
    if run.first is not None:
        print("First 01 at tick", run.first)
    else:
        print("Permanent silence proved at tick", run.stable)


if __name__ == "__main__":
    main()
