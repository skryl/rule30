"""Repeated remote borrow commands and a single high-data intervention."""
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.debit.double_tape_pent_debit import bank, readings
from research.double_tape_pent.rewrite_watch.double_tape_pent_rewrite_watch import patch, wait

INTERVAL = 9694
EDIT = (5828, -78)


def watch(blocks, *, initial=0, edit=None, full=False, backend="auto"):
    """Observe (value, width, gap, polarity) blocks on one station.

    Optional edit=(i,1..4) flips one write of the high bit of an
    active zero pair. Measurements include the unedited command.
    """
    program = tuple(bank(x, [(width, gap)], digit=d)[0] for x, width, gap, d in blocks)
    if not program:
        raise ValueError("expected at least one block")
    if edit is not None:
        i, r = edit
        if i not in range(len(program)) or r not in range(1, 5):
            raise ValueError("expected a valid block and a write in 1..4")
        p = program[i]
        if p != bank(0, [(2, p.distance)])[0]:
            raise ValueError("edit requires a zero pair with zero polarity")
    p = patch(program, initial, full=full, backend=backend)
    starts = tuple(t+wait(p.m) for t in p.ticks[:-1])
    data, flip = readings(p.row, program, starts, initial=initial, edit=edit, backend=backend)
    if edit is not None and data[edit[0]].signal:
        raise ValueError("the selected pair is inactive")
    return p, data, flip


def cycle(n=3, *, initial=0, strike=None, full=False, backend="auto"):
    """Finite observation of the repeating 0,1,1 command pattern.

    strike=k edits a data cell at the first block of zero-based round k.
    """
    _natural(n)
    edit = None
    if strike is not None:
        _natural(strike)
        if initial:
            raise ValueError("the selected pair must be active")
        edit = 3*strike, 4
    blocks = ((0, 2, 9, int(i % 3 != 0)) for i in range(n))
    return watch(blocks, initial=initial, edit=edit, full=full, backend=backend)


if __name__ == "__main__":
    for k in (None, 0, 1):
        p, data, flip = cycle(6, strike=k)
        print(flip, [r.command for r in data], [r.updated for r in data], p.hits(flip=flip))
