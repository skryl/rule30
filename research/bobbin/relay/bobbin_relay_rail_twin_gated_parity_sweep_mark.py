"""Two independent finite cursors testing a debit by exact co-location."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep as sweep
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


EARLY = (12, 5, 24, 26, 4, 17, 10, 10, 10, 10, 10)


def mark(row, width):
    """Toggle the one width bit at time zero. Keep both external backgrounds."""
    if width < 0:
        raise ValueError("negative width")
    f = sweep.bank.taps(width+2)[-1]
    at = -908-f
    pad = max(0, row.start-at)
    pad += (-pad) % len(row.left)
    start = row.start-pad
    data = "".join(str(row[i]) for i in range(start, row.start)) + row.data
    i = at-start
    if i >= len(data):
        raise ValueError("expected a bank launch")
    return Row(data[:i]+str(row[at] ^ 1)+data[i+1:], start, row.left, row.right)


def guide(mode, word):
    """Ages 0 to 26 search. Modes 27 to 31 hold one of five offsets."""
    if mode >= 27:
        return 1, mode
    if mode >= 16:
        changed = word ^ EARLY[mode-16]
        if changed:
            return 1, 27+(changed & -changed).bit_length()-1
    return -4, min(26, mode+1)


def decide(choice, flag):
    if flag is None:
        return None if choice is None else False
    return choice is None or flag <= choice


class Report(NamedTuple):
    backend: str
    lock: int
    alert: int
    paid: int
    guard: int
    tick: int
    cursor: int
    flag: int | None
    choice: int | None
    zero: bool


def observe(row, budget, *, top=225, backend="auto"):
    """One forward traversal. The guide's state is invisible while separated."""
    qs = [(t, t-908-top, top-19) for t in range(budget+1)]
    engine, data = sample(row, qs, backend)
    guide_x = x = -951
    mode = 0
    armed = False
    for t, (q, bits) in enumerate(zip(qs, data)):
        def read(z, span):
            a = z-q[1]
            if not 0 <= a <= len(bits)-span:
                raise ValueError("incomplete recording")
            return bits[a:a+span]

        if not armed:
            word = read(x, 14)
            packet = sweep.bank.head.read(word)
            if packet is None:
                x += sweep.bank.head.move(word)
            else:
                p, c = packet
                alert, state, armed = t, 0, True
        if armed:
            if state < 21:
                x -= 2 if p and state < 7 else 3
            else:
                choice = sweep.inspect(p, state-21, int(read(x-4, 5), 2))
                flag = mode-27 if x == guide_x and mode >= 27 else None
                status = decide(choice, flag)
                if status is not None:
                    return Report(engine, lock, alert, p, c, t, x, flag, choice, status)
                x -= 4
            state = min(31, state+1)
        move, new = guide(mode, int(read(guide_x-4, 5), 2) if mode < 27 else 0)
        if mode < 27 <= new:
            lock = t
        mode = new
        guide_x += move
    raise ValueError("no report in this recording")


def verify(j, c, *, width=6, backend="auto"):
    if not 0 <= width <= 6:
        raise ValueError("only six-bit compact counts")
    row = mark(sweep.compact(j, c, backend=backend), width)
    hit = observe(row, 26040, backend=backend)
    k = 32-j//2-(j != 0)
    f = sweep.bank.taps(width+2)[-1]
    if hit.lock != 16+(f-123)//5:
        raise AssertionError("incorrect guide lock")
    if (hit.paid, hit.guard, hit.zero) != (int(j != 0), c, k % (1 << width) == 0):
        raise AssertionError((j, c, width, k, hit))
    return hit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all even rear counts and both guards")
    args = parser.parse_args()
    values = range(0, 63, 2) if args.full else (0, 30, 46, 54, 58, 60, 62)
    ties = zero = 0
    for j in values:
        for c in range(2):
            hit = verify(j, c)
            ties += hit.flag is not None and not hit.zero
            zero += hit.zero
            if not c and j in (0, 30, 46, 54, 58, 60, 62):
                print(j, hit, flush=True)
    print(len(values)*2, "orbits,", zero, "zero,", ties, "nonzero in guide block")


if __name__ == "__main__":
    main()
