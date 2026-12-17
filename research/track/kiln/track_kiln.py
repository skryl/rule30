"""Ordinary Rule 30 arrays for four passes of the eight-rule program 01."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track.signal.track_signal import encode, table

# The two cells at offsets 123 and 124 are zero in every mask.
PITCH = 170
MASKS = (
    0x10003007EDD34A98184F85C5DCC21459D32,
    0x10003007EDC030A0184F85C5D0000000000,
    0x10003007EDD34A98184F85C5DCC21DCF5D6,
    0x10003007EDC030A0184D85C5DCC21459D32,
)
DATES = (0, 17, 30, 59, 77)
CONTACTS = ((77, 86, 766), (98, 107, 758), (306, 315, 675), (501, 510, 626))
# Smaller, independent two-pass version. These two masks differ only at the west end.
SHORT = (
    "11001010100101100101110110111111000000000110",
    "00101000011000000001110110111111000000000110",
)


def board(w):
    """A fixed periodic choice of masks with a raw X letter at offset 123."""
    return Row("".join(f"{MASKS[i % 4] | (1 << (123+int(a))):0170b}"[::-1]
                       for i, a in enumerate(binary(w))))


def small(w):
    """The 68-cell block of TrackKilnBlock."""
    return Row("".join(SHORT[i % 2]+encode(a)+"0000010000000000"
                       for i, a in enumerate(binary(w))))


def source(w, count, payload="01"):
    """Literal single-bit tag steps, independent of all Rule 30 samples."""
    p = Program(table(payload))
    phase, tape, pops = 0, encode(w), 0
    yield pops, phase, tape
    for _ in range(count):
        pops += len(tape)
        for phase, tape in p.states(tape, len(tape), phase):
            pass
        yield pops, phase, tape


@dataclass(frozen=True)
class Visit:
    tick: int
    pops: int
    cursor: int
    tape: str
    slots: tuple[str, ...]


def replay(w, *, short=False, payload="01", backend="auto"):
    """Read the slots first. Only then compare with the source machine."""
    binary(w)
    if not short and (len(w) % 2 != 1 or payload != "01"):
        raise ValueError("four passes require an odd input length and payload 01")
    pitch = 68 if short else PITCH
    row = small(w) if short else board(w)
    fields = ((44, 8), (35, 12), (30, 8)) if short else (
        (123, 8), (114, 12), (109, 8), (83, 20), (77, 16))
    visits = []
    windows = [(DATES[r], pitch*i+j, width)
               for r, (j, width) in enumerate(fields)
               for i in range(0, len(w), 1 if r <= 2 else 2)]
    _, raw = sample(row, windows, backend) if windows else (backend, ())
    frames = iter(raw)
    for r, (pops, phase, tape) in enumerate(source(w, len(fields)-1, payload)):
        slots = tuple(next(frames) for _ in range(0, len(w), 1 if r <= 2 else 2))
        if r == 2:
            if any("1" in s for s in slots[1::2]):
                raise AssertionError(("unused X slot", slots))
            result = "".join(slots[::2])
        elif r == 3:
            result = "".join(s[:20 if s[11] == "1" else 12] for s in slots)
            if any(s[11] == "0" and "1" in s[12:] for s in slots):
                raise AssertionError(("Y padding", slots))
        elif r == 4:
            if any("1" in s for s in slots[::2]):
                raise AssertionError(("discarded record", slots))
            result = "".join(s[:16 if s[9] == "1" else 8] for s in slots[1::2])
            if any(s[9] == "0" and "1" in s[8:] for s in slots[1::2]):
                raise AssertionError(("X padding", slots))
        else:
            result = "".join(slots)
        if result != tape:
            raise AssertionError((DATES[r], tape, result))
        visits.append(Visit(DATES[r], pops, phase, tape, slots))
    return tuple(visits)


def band(w, i):
    binary(w)
    if i < 0 or i % 4 != 2 or i+7 > len(w) or w[i+1:i+4] != "000":
        raise ValueError("the seven slots must start at i=2 mod 4 and read a000bcd")
    return int(w[i]), int(w[i+4])


def answer(a, b):
    return str(a)+str((1-a) & b)


def end_source(w):
    """The final two slots begin after an even number of earlier output letters."""
    i = len(w)-7
    band(w, i)
    earlier = w[2:i:4]
    size = len(earlier)+earlier.count("1")
    if size % 2:
        raise ValueError("the preceding expanded length must be even")
    pops, cursor, tape = tuple(source(w, 6))[-1]
    start = 8*(size//2+1)
    return pops, cursor, tape, (tape+"0"*8)[start:start+2]


def trial(w, i, switches="00000", *, backend="auto"):
    """Two optional changes at tick 77 and three subsequent single-site changes.

    Raw readings are taken before any switch at their own tick. All-zero
    switches give an ordinary trajectory.
    """
    a, b = band(w, i)
    if len(binary(switches)) != 5:
        raise ValueError("five switch bits required")
    f, g, r, s, t = map(int, switches)
    base = PITCH*i
    edits = [(k, base+j) for k, j, change in
             ((77, 86, f), (77, 766, g), (98, 758, r), (306, 675, s), (501, 626, t))
             if change]
    windows = [(k, base+j, 1) for k, p, q in CONTACTS for j in (p, q)]
    windows.append((592, base+592, 2))
    _, seen = sample(board(w), windows, backend, flips=edits)
    u, v = a ^ f, b ^ g
    expected = [a, b, u, v, u, v ^ r, u, v ^ r ^ s]
    if seen[:-1] != list(map(str, expected)) or seen[-1] != answer(u, v ^ r ^ s ^ t):
        raise AssertionError((w, switches, seen, expected))
    return tuple((k, j, value) for (k, j, _), value in zip(windows, seen, strict=True))


def feed(w, i, switches="000", *, backend="auto"):
    """Earlier interventions in the right slot only, at ticks 17, 30 and 59."""
    a, b = band(w, i)
    if len(binary(switches)) != 3:
        raise ValueError("three switch bits required")
    u, v, r = map(int, switches)
    base = PITCH*i
    edits = [(k, base+j) for k, change, cells in
             ((17, u, (796, 797)), (30, v, (789, 790)), (59, r, (774,)))
             if change for j in cells]
    windows = [(k, base+j, 1) for k, j in
               ((17, 797), (30, 790), (59, 774), (77, 766), (501, 626))]
    windows.append((592, base+592, 2))
    _, seen = sample(board(w), windows, backend, flips=edits)
    q = b ^ u ^ v ^ r
    expected = [str(g) for g in (b, b ^ u, b ^ u ^ v, q, q)]+[answer(a, q)]
    if seen != expected:
        raise AssertionError((w, switches, seen, expected))
    return tuple(seen)


def gap(backend="auto"):
    """The left operand's tick-59 intervention can corrupt the later answer."""
    windows = ((77, 417, 16), (592, 932, 2))
    _, observed = sample(board("0"*9), windows, backend, flip=(59, 434))
    if observed != [encode("01"), "01"] or observed[1] == answer(1, 0):
        raise AssertionError(observed)
    return tuple(observed)


def local(backend="python"):
    """Every combination of three edits at either kind of live slot."""
    for keep, a, u, v, r in product((0, 1), repeat=5):
        i = 2*keep
        w = "0"*i+str(a)
        j = PITCH*i
        windows = ((17, j+114, 12), (30, j+109, 8), (59, j+59, 52), (77, j+77, 16))
        changes = [(k, j+site) for k, change, sites in
                   ((17, u, (116, 117)), (30, v, (109, 110)), (59, r, (94,)))
                   if change for site in sites]
        _, observed = sample(board(w), windows, backend, flips=changes)
        t = a ^ u ^ v
        guard = ("100100101011000000000010", "000000100100011110010111")[keep]
        mid = encode(("0", "01")[t], 2).ljust(28, "0")
        final = encode(("0", "01")[t ^ r]).ljust(16, "0") if keep else "0"*16
        expected = [encode(str(a), 2)+"0000", encode(str(a ^ u)), guard+mid, final]
        if observed != expected:
            raise AssertionError((w, u, v, r, expected, observed))


def check():
    local()
    for a, b, c, d in product("01", repeat=4):
        w = "00"+a+"000"+b+c+d
        replay(w, backend="python")
        for bits in product("01", repeat=5):
            trial(w, 2, "".join(bits), backend="python")
        for bits in product("01", repeat=3):
            feed(w, 2, "".join(bits), backend="python")
    gap("python")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="000000100")
    parser.add_argument("--short", action="store_true", help="two passes, any length")
    parser.add_argument("--payload", default="01")
    parser.add_argument("--pair", type=int, help="start of seven-slot band, zero-based")
    parser.add_argument("--switches", default="00000", help="diagnostic flips at 77,77,98,306,501")
    parser.add_argument("--feed", help="diagnostic right-slot flips at 17,30,59")
    parser.add_argument("--check", action="store_true", help="exhaust the finite gate cases")
    args = parser.parse_args()
    if args.check:
        check()
        print("32 block cases, 512 contact cases, 128 upstream cases and the counterexample passed")
        return
    print("Ordinary trajectory")
    print("tick  source pops  cursor  tape length  raw slots")
    for r in replay(args.word, short=args.short, payload=args.payload):
        print(f"{r.tick:4} {r.pops:12} {r.cursor:7} {len(r.tape):12}", " ".join(r.slots))
    if args.pair is not None:
        if args.short:
            parser.error("the seven-slot gate requires the 170-cell layout")
        observations = trial(args.word, args.pair, args.switches)
        print("Contact trajectory", "diagnostic" if "1" in args.switches else "ordinary")
        for t, j, s in observations:
            print(f"{t:4}  site {j:5}  {s}")
        if args.pair+7 == len(args.word) and "1" not in args.switches:
            try:
                pops, _, _, s = end_source(args.word)
            except ValueError:
                print("Earlier length is odd. Only the local gate is certified.")
            else:
                if s != observations[-1][2]:
                    raise AssertionError("sixth-generation high positions disagree")
                print("Sixth-generation pair", s, "after", pops, "source pops")
        if args.feed is not None:
            print("Separate upstream test", feed(args.word, args.pair, args.feed))
    elif args.feed or "1" in args.switches:
        parser.error("choose --pair for a diagnostic")


if __name__ == "__main__":
    main()
