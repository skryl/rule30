"""A seven-sweep orbit of the literal five-rule Bobbin source.

A compiled Boolean changes only record 4's marked site, 64, in the
generated queue. Its presence selects the orbit. Deletion drains.
"""
from argparse import ArgumentParser
from itertools import product

from research.cyclic.scan_bobbin_circuit import cyclic_scan_bobbin_circuit as c
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

TIP = '4342420140131210103424034121'
RING = TIP+'23342342133413'
LAST_TIP = '121010342403412123342342133413'
LAST_RING = LAST_TIP+'434242014013'
PHASES = (0, 4, 2, 1, 2, 3, 2)
WIDTHS = (124, 123, 114, 126, 126, 119, 118)


def children(residues):
    return ''.join(TABLE[int(r)] for r in residues)


def seed(n):
    if n < 0:
        raise ValueError("negative ring count")
    return '00' + children(LAST_RING*n + LAST_TIP)


def lap(n, periods):
    """Check boundaries and raw tapes for the requested complete laps."""
    frames = list(c.generations(seed(n), 7*periods+1))
    first = State(0, tuple(map(int, RING*n+TIP)))
    for j, now in enumerate(frames[:-1]):
        after = frames[j+1]
        if now.state.write != PHASES[j % 7] or len(after.tape) != 170*n+WIDTHS[j % 7]:
            raise AssertionError("phase or length mismatch")
        if j % 7 == 0 and now.state != first:
            raise AssertionError("changed wheel")
        if j >= 7 and (after.tape != frames[j-6].tape or
                       after.time != frames[j-6].time+1190*n+850):
            raise AssertionError("failed raw period")
    return frames


def record(r, bit):
    offset = (r+2) % 5+3
    return '0'*offset + bit + '0'*(14-offset)


def literal(word):
    return ''.join(record(j, bit) for j, bit in enumerate(word)) + '0'*(len(word) % 5)


def control(formula):
    return [False]*4 + [formula] + [b == '1' for b in seed(0)[5:]]


def board(formulas, assignment):
    """Draw exactly the circuit layout, sharing identical constant substrings."""
    n = c.rounds(formulas)-3
    cache = {}
    parts = []
    for j, g in enumerate(formulas):
        key = j % 5, g
        if key not in cache:
            cache[key] = c.draw(c.route(n, j, c.layout(g, n//3)), assignment)
        parts.append(cache[key])
    parts.append(c.draw(c.fixed(n+2, '3'*(len(formulas) % 5)), assignment))
    return ''.join(parts)


def launch(formula, assignment):
    forms = control(formula)
    word = board(forms, assignment)
    for now in c.generations(word, c.rounds(forms)):
        pass
    target = seed(0)
    b = c.value(formula, assignment)
    if not b:
        target = target[:4] + '0' + target[5:]
    if now.time % 5 or now.tape != literal(target):
        raise AssertionError("not the requested generated record")
    return now


def check(word):
    """Return the elapsed commands to extinction, or None for the exact orbit."""
    frames = list(c.generations(word, 30))
    if word[64] == '1':
        ref = lap(0, 4)
        for now, direct in zip(frames[1:], ref[1:]):
            if now.tape != direct.tape or now.time-direct.time != 1680:
                raise AssertionError("missed post-read clock tape")
        return None
    if any(not s.tape for s in frames[:29]) or frames[29].state.ones or frames[30].tape:
        raise AssertionError("missed drain trajectory")
    return frames[30].time


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--gated', action='store_true', help='use the AND board, four assignments')
    args = parser.parse_args()
    formula = c.both('a', 'b') if args.gated else 'a'
    print('source cells', c.input_size(control(formula)))
    for a, b in product((False, True), (False, True) if args.gated else (False,)):
        now = launch(formula, {'a': a, 'b': b})
        edited = now.tape[:64] + str(1-int(now.tape[64])) + now.tape[65:]
        print(int(a), int(b), 'at', now.time, 'site 64', now.tape[64],
              'drain after', check(now.tape), 'after toggle', check(edited))
    for n in (0, 1, 12):
        frames = lap(n, 4)
        print('rings', n, 'raw period', frames[8].time - frames[1].time)


if __name__ == '__main__':
    main()
