"""One period-13 station, four literal inputs, two distinct times to emptiness."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits, step
from research.compass_queue.overview.compass_queue import launch
from research.watch_head_canal.overview.watch_head_canal import SAFE

TAPES = ("0", "1", "01", "11")


def payload(tape):
    """The common 39-bit preparation, with independent switches at 34 and 27."""
    if tape not in TAPES:
        raise ValueError("expected 0, 1, 01 or 11")
    return 0x5CA52E7E9C ^ (int(tape[0]) << 33) ^ ((len(tape)-1) << 26)


def moving(x, n):
    for _ in range(n):
        x ^= (x >> 1) | (x >> 2)
    return x


class Contact(NamedTuple):
    tape: str
    tick: int
    site: int
    value: int


def contacts(tape):
    """Independent Queue check up to the first two launches or emptiness.

    The moving clock is diagnostic. No contact goes into the stationary test.
    """
    x = payload(tape)
    table = "".join(str((moving(x, 1) >> i) & 1) for i in range(36, 39))
    if table != "011" or moving(x, 2) >> 35 != x >> 35:
        raise AssertionError(("wrong raw header or clock", table))
    start = launch(0, tape)
    out = []
    for j, rule in ((0, table[:1]), (3, table[1:]), (6, None)):
        t = 2*(launch(j, tape)-start)
        i = j + (1 if tape else 2)
        r = (x ^ moving(x, 2 << i)).bit_length()
        if not r:
            raise AssertionError("tap outside eastern word")
        bit = (moving(x, t) >> (r-1)) & 1
        if bit != (int(tape[0]) if tape else 1):
            raise AssertionError(("bad contact", tape, t, r, bit))
        out.append(Contact(tape, t, r+t, bit))
        if not tape or (j == 3 and tape[0] == "1"):
            break
        tape = tape[1:] + (rule if tape[0] == "1" else "")
    return tuple(out)


class Result(NamedTuple):
    returns: int
    operand: int | None
    first_break: int | None
    lock: int | None


def replay(tape, edit=None, horizon=800):
    """Check the face every tick. Optional (tick, site) complements one cell."""
    if horizon < 0 or edit is not None and not (0 <= edit[0] <= horizon and edit[1] >= 1):
        raise ValueError("need a nonnegative horizon and an eastern edit in range")
    row, origin = load(payload(tape), horizon)
    trigger = operand = lock = None
    count = 0
    for t in range(horizon+1):
        if edit is not None and edit[0] == t:
            row ^= 1 << (origin+edit[1])
        east = row >> (origin+1)
        if lock is None and t % 13 == 0 and east % 2048 in SAFE:
            lock = t
        if t >= 17 and t % 13 == 4:
            if east % 8 != 3:
                raise AssertionError(("bad entrance", t))
            z = (east >> 3) & 31
            if permits(z):
                count += 1
            else:
                operand, trigger = z, t
        face = (row >> (origin-3)) & 15
        if face != NORMAL[t % 13]:
            if face != BREAK or trigger != t-8:
                raise AssertionError(("unexpected departure", t, face))
            return Result(count, operand, t, lock)
        row = step(row)
    return Result(count, operand, None, lock)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape", choices=TAPES)
    p.add_argument("--edit", type=int, nargs=2, metavar=("TICK", "SITE"))
    p.add_argument("--horizon", type=int, default=800)
    a = p.parse_args()
    print("initial eastern word", hex(payload(a.tape)))
    print("unmodified contacts", contacts(a.tape))
    print("edit", a.edit, "horizon", a.horizon)
    print(replay(a.tape, a.edit, a.horizon))
