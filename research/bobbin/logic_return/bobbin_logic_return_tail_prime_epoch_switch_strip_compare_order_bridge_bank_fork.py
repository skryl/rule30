"""Read the nine-cell demultiplexer and the 17-cell three-input controller."""

from dataclasses import dataclass
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail as rail


bank = rail.bank
TRIPLES = tuple(product(range(2), repeat=3))


def row(q, r, s=None):
    if q not in (0, 1) or r not in (0, 1) or (s is not None and s not in (0, 1)):
        raise ValueError("binary pins required")
    word = 0x73 | (q << 3) | (r << 8)
    if s is None:
        return bank.Row(f"{word:09b}"[::-1])
    return bank.Row(f"{word | 0x2400 | (s << 16):017b}"[::-1])


def first(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), None)


def pair(q, *, backend="auto"):
    windows = [(t, -t, 30) for t in range(85)]
    rows = []
    for r in (0, 1):
        engine, frames = bank.sample(row(q, r), windows, backend)
        rows.append(frames)
        if int(frames[4][8]) != q & r:
            raise AssertionError("first branch")
        for t in range(36, len(frames)-8, 8):
            split = tuple(int(frames[t][i]) for i in (3, 8, 29))
            if split != (q, q & r, (1-q) & r):
                raise AssertionError(("demultiplexer", t))
            if int(frames[t+3][29]) != r or frames[t+8] != frames[t]:
                raise AssertionError(("reassembly", t))
    differences = tuple(first(a, b) for a, b in zip(*rows))
    if any((j == 8) != (t < 3 or q == 1) for t, j in enumerate(differences)):
        raise AssertionError("first address")
    if not q and differences.index(29) != 33:
        raise AssertionError("first permanent move")
    return engine, differences


def program(a, b, c):
    """Three requested commands, 0 to clear and 1 to invert."""
    if (a, b, c) not in TRIPLES:
        raise ValueError("three binary commands required")
    q, r = a ^ b, a ^ c
    return q, r, a ^ ((1-q) & r)


@dataclass(frozen=True)
class Record:
    flight: rail.Flight
    third: tuple
    modes: tuple
    latch: tuple


def play(q, r, s, k=0, *, backend="auto"):
    if k < 0:
        raise ValueError("nonnegative repeat count required")
    start = 332+16*k
    depart = start+7
    contact = depart+183
    route = rail.path(32, 400, contact)
    early = [(t, -t, 33) for t in range(start, depart+1)]
    late = [(t, 398-t, 6) for t in range(contact, contact+17)]
    # At a shared tick the initial/boundary windows are intentionally duplicated.
    engine, raw = bank.sample(row(q, r, s), early+route[:-1]+late, backend)
    pair = raw[:len(early)]
    frames = [tuple(map(int, frame)) for frame in raw[-len(late):]]
    path_data = raw[len(early):-len(late)]+[str(frames[1][2])]
    f = rail.read(32, 400, contact, path_data)
    a, b = q & r, (1-q) & r
    if (pair[0][3], pair[0][8], pair[0][29]) != tuple(map(str, (q, a, b))):
        raise AssertionError("lost branch")
    actual = (pair[3][29], pair[5][29], pair[6][31], pair[6][32], pair[7][32])
    if tuple(map(int, actual)) != (r, b, 1-b, 1-r, b):
        raise AssertionError("incorrect reassembly or departure")
    if (f.sent, f.mask, f.received, f.old, f.new) != (b, 0, b, s, s ^ b):
        raise AssertionError("flight")
    third = tuple(frame[2] for frame in frames[:5])
    if third != (s, s ^ b, s ^ b ^ q, s ^ a, s ^ b):
        raise AssertionError("third bit sequence")
    if frames[8][2] != 1-s or frames[16][2] != s:
        raise AssertionError("third bit return")
    modes = third[1:4]
    latch = tuple(frame[5] for frame in frames[2:6])
    if program(*modes) != (q, r, s):
        raise AssertionError("command compiler")
    if latch[0] != (s & (1-a)):
        raise AssertionError("old latch")
    for i, mode in enumerate(modes):
        if frames[i+2][3:5] != (1, 1-mode) or latch[i+1] != (mode & (1-latch[i])):
            raise AssertionError(("controlled write", i))
    if latch[1] != (r & int(q == s)) or latch[3] != (s & (q ^ r)):
        raise AssertionError("latch output")
    return engine, Record(f, third, modes, latch)


def chronology(q, r, *, backend="auto"):
    windows = [(t, -t, 401) for t in range(561)]
    frames = [bank.sample(row(q, r, s), windows, backend)[1] for s in (0, 1)]
    where = tuple(first(a, b) for a, b in zip(*frames))
    start = where.index(400)
    if any(j != 400 for j in where[start:]):
        raise AssertionError("S moved a second time")
    for history in frames:
        if history[start:-16] != history[start+16:]:
            raise AssertionError("prefix return")
    return start


if __name__ == "__main__":
    for q in (0, 1):
        engine, sites = pair(q)
        print(engine, "Q", q, "first different ray at tick 33", sites[33])
    for q, r in rail.relay.PAIRS:
        print("Q R", q, r, "S first at ray 400", chronology(q, r))
        for s in (0, 1):
            name, record = play(q, r, s)
            print(name, q, r, s, record)
