"""A runtime 11 append, two one-cell vetoes, and one-cell rescue."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import cover
from research.quick_stop.binary.quick_stop_binary import age
from research.quick_stop.free.quick_stop_free import install, verify
from research.quick_stop.free_look.quick_stop_free_look import observe
from research.general.rule30.rule30 import Program

PROGRAM = Program(("", "11", "100"))
STRIP = 0x3CC2A5A8E
DIGITS = (176, 172)
LEAD = 39
HEADER = 75
WRITE = 6
DONE = 106


def bits(tape):
    if tape not in ("00", "01"):
        raise ValueError("expected 00 or 01")
    return 0x72809869A9 | int(tape[1]) << 32


def seed(tape):
    return STRIP | (bits(tape) << 38)


def encode(tape):
    return install(seed(tape))


def tap(tape, j):
    z = bits(tape)
    return LEAD+(evolve(z, 2 << j) ^ z).bit_length()-1


def commands(tape):
    """Three ordinary launch rows, ending right after the second pop."""
    bits(tape)
    return tuple((2*(age(i, w)-age(0, tape)), phase, w)
                 for i, (phase, w) in enumerate(PROGRAM.states(tape, 2)))


def validate(backend="auto"):
    """Read both tap values at all four two-bit ages on the same orbit."""
    x = encode("01")
    for tape in ("00", "01"):
        z = bits(tape)
        assert z >> 36 == evolve(z, 2) >> 36 == 7
        assert [tap(tape, j) for j in range(1, 4)] == [73, 71, 70]
        assert encode(tape)[73] == 0 and encode(tape)[71] == int(tape[1])
    assert [tap("01", j)+DONE for j in (3, 4)] == list(DIGITS)
    assert seed("01") ^ seed("00") == 1 << 70
    for q in ("00", "10", "01", "11"):
        t = 2*(age(2, q)-age(0, "01"))
        _, rows = sample(x, [(t, t+66, 5)], backend)
        assert rows[0][4]+rows[0][0] == q
    assert commands("01") == ((0, 0, "01"), (6, 1, "1"), (106, 2, "11"))
    assert commands("00") == ((0, 0, "00"), (6, 1, "0"), (18, 2, ""))


@dataclass(frozen=True)
class Result:
    tape: str
    writer_flip: bool
    received: str
    assigned: str
    changes: tuple[tuple[int, int], ...]
    warning: int | None
    operand: int | None
    stop: int | None
    quiet_from: int | None


def replay(tape="01", *, writer_flip=False, assign=None, backend="auto"):
    """Run ordinary Rule 30, with only the explicitly requested diagnostics."""
    x = encode(tape)
    if writer_flip and tape != "01":
        raise ValueError("the writer veto applies to 01")
    if assign is not None and assign not in ("00", "01", "10", "11"):
        raise ValueError("expected two assigned bits")
    edits = [(WRITE, 77)] if writer_flip else []
    _, check = sample(x, [(WRITE, 72, 6), (DONE, 172, 5)], backend, flips=edits)
    assert check[0][5] == str(int(tape == "00"))
    if tape == "01":
        assert check[0][4]+check[0][0] == "00"
    received = check[1][4]+check[1][0]
    assert received == ("11" if tape == "01" and not writer_flip else "01")
    if assign is None:
        assign = received
    edits.extend((DONE, j) for j, a, b in zip(DIGITS, assign, received) if a != b)

    n = 11*76
    windows = [(t, 0, 36) for t in range(n)]
    head = [(t, HEADER+t, 5) for t in range(0, n, 2)]
    engine, rows = sample(x, windows, backend, flips=edits)
    _, header = sample(x, head, backend, flips=edits)
    assert set(header) == {"11100"}
    result = verify(engine, rows)
    active = tape == "01" and assign == "11"
    expected = (736 if writer_flip else 692) if active else None
    op = (125 if writer_flip else 39) if active else None
    assert result.stop == expected and result.operand == op
    warning = expected-43 if active else None
    assert observe(rows) == ([(warning, op)] if active else [])
    capture = None
    if not active:
        quiet = cover(False)[0][1]
        capture = next(t for t in range(0, n, 11)
                       if int(rows[t][1:36][::-1], 2) in quiet)
    return Result(tape, writer_flip, received, assign, tuple(edits), warning, op,
                  result.stop, capture)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    validate(args.backend)
    for tape in ("00", "01"):
        print(commands(tape))
        writers = (False, True) if args.edits and tape == "01" else (False,)
        for veto in writers:
            for q in (("00", "01", "10", "11") if args.edits else (None,)):
                print(replay(tape, writer_flip=veto, assign=q, backend=args.backend))


if __name__ == "__main__":
    main()
