"""Replay finite slices of the same infinite Duet controller."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import carrier29_rim_duet_bridge as b
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.rule30.rule30 import Row


def width(bank):
    return 10841+31344*len(bank.pairs())


def ticks(bank):
    return 7768+22712*len(bank.pairs())


def initial(r):
    """Encode a nonnegative integer by neutral blocks and a unary residue."""
    if r < 0:
        raise ValueError("negative count")
    blocks, rem = divmod(16*r, 3416)
    return "1"*(rem+1)+"0"*(3408+203*blocks-rem)


def operand(r, short):
    if not short:
        return 3409, initial(r)
    if r < 0 or r % 427:
        raise ValueError("short input requires a nonnegative multiple of 427")
    return 1, "1"+"0"*(406*(r//427))


@lru_cache(maxsize=3)
def material(bank, steps, length):
    """The nearest steps*width rays of the fixed point.

    The zero fill farther west in board() is unused. Increasing the requested
    extent leaves all prepared cells of a shorter slice unchanged.
    """
    if steps <= 0:
        raise ValueError("positive number of steps required")
    payload = ""
    for _ in range(steps):
        payload = b._bank(bank, payload, False)
        payload = b._undo(payload, 26, b.LEAD, False)+b.PLATE
        payload = b._sensor(payload, 0, False)
    if len(payload) != steps*width(bank):
        raise AssertionError("bad material width")
    return b._undo(payload, 23+5*length, 6+488*length, False)


def board(r, bank, steps, *, short=True):
    """A finite slice of the orbit. The variable input ends at site −1."""
    length, bits = operand(r, short)
    src = b.q.counter.board(bits)
    patch = material(bank, steps, length)
    return Row(patch+src.data, -1-len(patch), "0", src.right)


def schedule(r, bank, steps, short):
    length = 1 if short else 3409
    start = 6+488*length+b.q.base(0)
    for j in range(steps):
        yield b.Stage(start+j*ticks(bank), 2+9717+j*width(bank),
                      r if j == 0 else len(bank.positive))


def observe(r, bank, steps, *, short=True, edit=None, backend="auto"):
    """Observe every pair, terminal word, flag and common trit history."""
    if edit is not None and not 0 <= edit < steps-1:
        raise ValueError("need a later register after the edited step")
    row = board(r, bank, steps, short=short)
    stages = tuple(schedule(r, bank, steps, short))
    return b._scan(row, stages, steps, False, edit, backend)


def check(report, r, bank, edit=None):
    """Evaluate the repeated source function after observing the physical result."""
    b._check(report, r, (bank,)*(len(report.registers)-1), edit)
    last = report.registers[-1]
    if last.high != last.selected:
        raise AssertionError("wrong final bridge flag")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, help="initial count, a multiple of 427 in short mode")
    parser.add_argument("bank", help="one repeated pair of words POSITIVE,ZERO")
    parser.add_argument("--steps", type=int, default=4, help="number of observed contacts")
    parser.add_argument("--full", action="store_true", help="use the longer loader for arbitrary counts")
    parser.add_argument("--edit", type=int, help="diagnostic high-bit intervention by step")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    bank = Banks(*args.bank.split(","))
    report = observe(args.count, bank, args.steps, short=not args.full,
                     edit=args.edit, backend=args.backend)
    print(report.engine)
    for j, (stage, rec) in enumerate(zip(schedule(args.count, bank, args.steps, not args.full),
                                         report.registers, strict=True)):
        rounds = len(rec.rounds)-1
        print(j, "high", rec.high, "branch", rec.selected, "rounds", rounds,
              "contact", stage.start+8, "terminal", stage.start+464*rounds+44)
    check(report, args.count, bank, args.edit)


if __name__ == "__main__":
    main()
