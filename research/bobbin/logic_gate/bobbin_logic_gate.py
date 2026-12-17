"""Two optional input highs choose a genuine quinary output high in four sweeps."""
from argparse import ArgumentParser
from functools import cache
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, scan
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import step

PAIRS = tuple(product(range(2), repeat=2))
INPUTS = tuple((4, 1+a, a+b, (3+a+b) % 5) for a, b in PAIRS)
START = "2203144314"
KNOBS = ("11411", "400001111", "000200", "002000")
NAND = (1, 1, 1, 0)


def check(goal):
    if len(goal) != 4 or any(d not in range(5) for d in goal):
        raise ValueError("use four output digits in the order 00, 01, 10, 11")


def program(goal):
    """The four independent adjustments certified by Gate.program.correct."""
    check(goal)
    return tuple(map(int, START + ''.join(w*d for w, d in zip(KNOBS, goal))))


def outputs(goal):
    check(goal)
    return tuple((1, a, (3+a+b) % 5, (g-2*b) % 5)
                 for (a, b), g in zip(PAIRS, goal))


@cache
def moves():
    steps = []
    for d in range(5):
        forward = {p: drive(p, (d,))[0] for p in product(range(5), repeat=4)}
        back = {q: p for p, q in forward.items()}
        if len(back) != 625:
            raise AssertionError("generator is not invertible")
        steps.append((forward, back))
    return tuple(steps)


def compact(goal):
    """Meet in the middle on the four requested histories at once."""
    target = outputs(goal)
    front, back = {INPUTS: ()}, {target: ()}
    seen_front, seen_back = front.copy(), back.copy()
    while front and back:
        reverse = len(front) >= len(back)
        current = back if reverse else front
        mine, other = (seen_back, seen_front) if reverse else (seen_front, seen_back)
        found = {}
        for s, word in current.items():
            for d, pair in enumerate(moves()):
                op = pair[reverse]
                t = (op[s[0]], op[s[1]], op[s[2]], op[s[3]])
                if t in mine:
                    continue
                w = (d,)+word if reverse else word+(d,)
                if t in other:
                    return other[t]+w if reverse else w+other[t]
                found[t] = mine[t] = w
        if reverse:
            back = found
        else:
            front = found
    raise AssertionError("no phase word")


def install(word, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected input bits")
    return ''.join('0'*d+'1'+'0'*(4-d) for d in word) + f'001000{int(b)}0{int(a)}'


class Replay(NamedTuple):
    input_bits: int
    sweep_four: int
    command_tick: int
    output: int
    appendant: str
    cursor: int


def replay(word, a, b, erase=False):
    """Use the original binary rules. Optionally clear the generated b after sweep one."""
    data = install(word, a, b)
    start = len(data)
    t, data = step(0, data)
    if erase:
        if not b:
            raise ValueError("no generated b to clear")
        position = len(data)-a-3
        if data[position-2:position+3] != "00100":
            raise AssertionError("missing b appendant")
        data = data[:position]+'0'+data[position+1:]
        b = 0
    for _ in range(3):
        t, data = step(t, data)
    last = data.rindex('1')
    output = (t+last) % 5
    cursor = (t+len(data)) % 5
    path = INPUTS[2*a+b]
    _, tail = drive(path, word)
    if scan(t, data) != State((output-2*b) % 5, tail+(output,)):
        raise AssertionError("wrong controller or output")
    _, next_tape = step(t, data)
    appendant = SOURCE.rules[output]
    if next_tape != ''.join(SOURCE.rules[i] for i in tail)+appendant:
        raise AssertionError("the output command was not executed")
    return Replay(start, t, t+last, output, appendant, cursor)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('digits', nargs='?', default='1110')
    parser.add_argument('--basis', action='store_true')
    args = parser.parse_args()
    goal = tuple(map(int, args.digits))
    word = (program if args.basis else compact)(goal)
    print(''.join(map(str, word)))
    for a, b in PAIRS:
        print(f'{a}{b}', replay(word, a, b))
