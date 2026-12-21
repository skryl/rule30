"""Compile every pair of five-state transition maps with only positive input pins."""

from argparse import ArgumentParser
from functools import cache
from heapq import heappop, heappush

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_switch as switch
from research.general.complexity.uniform import ID, compose
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# The direction convention is 'destination of state 0, ..., state 4'.
TABLE = {
    '0': (finger.UPDATE[0],)*2,
    '1': (finger.UPDATE[1],)*2,
    'X': finger.UPDATE,
    'L': ((4, 2, 0, 2, 1), (3, 4, 0, 2, 1)),
    'H': ((4, 2, 0, 3, 1), (4, 3, 3, 0, 1)),
}
TICKS = {'0': 6780, '1': 6780, 'X': 6780, 'L': 5196, 'H': 8424}
PINS = {'X': 6555, 'L': 4485, 'H': 5913}
PARTS = {**switch.TILES, 'P': finger.DIRECT[0], 'Q': finger.DIRECT[1]}
GENERATORS = ((0, 2, 1, 3, 4), (1, 0, 4, 2, 3), (1, 0, 3, 2, 2))
LIBRARY = (('10X11011', '001X101X0XXX', '001X1XL01XX'),
           ('00X00', 'XX0X0', '001H0001H0'))


def tiles(letter, bit):
    """Generate exactly the passive fields certified by the Lean proofs."""
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    choice = '2' if bit else '01'
    if letter == 'L':
        prefix, suffix = '1PX', 'Z'
        start = '212312044121112212110000111'
        end = '21212122110121002004121112212112222212112222212121212112'
    elif letter == 'H':
        prefix, suffix = 'XZ1XX', 'QXQP'
        start = '21231221133140001111411114111133'
        end = '2101101331411114121121212112'
    elif letter in TABLE:
        return finger.word(bit if letter == 'X' else int(letter))
    else:
        raise ValueError("unknown command")
    return (''.join(PARTS[c] for c in prefix) + start + choice + end
            + ''.join(PARTS[c] for c in suffix))


@cache
def field(letter, bit):
    return ''.join(finger.PHASE[int(t)] for t in tiles(letter, bit))


def action(word, bit):
    result = ID
    for letter in word:
        result = compose(result, TABLE[letter][bit])
    return result


def duration(word):
    return sum(TICKS[c] for c in word)


@cache
def catalog(side):
    """Find a fast word in the six certified macros, for one active side."""
    result = {}
    pending = [(0, '', ID)]
    while pending:
        cost, word, state = heappop(pending)
        if state in result:
            continue
        result[state] = word
        for g, part in zip(GENERATORS, LIBRARY[side], strict=True):
            dest = compose(state, g)
            if dest not in result:
                heappush(pending, (cost+duration(part), word+part, dest))
    if len(result) != 5**5:
        raise RuntimeError("incomplete transformation library")
    return result


def compile_pair(low, high):
    """Program one bit-selected transition, possibly many copies of that bit."""
    try:
        return catalog(0)[tuple(low)] + catalog(1)[tuple(high)]
    except KeyError as error:
        raise ValueError("expected two maps on states 0-4") from error


def install(program, inputs):
    """program consists of (input index, command word) pairs."""
    tape = [finger.START]
    for i, word in program:
        if not 0 <= i < len(inputs) or inputs[i] not in (0, 1):
            raise ValueError("missing or invalid input bit")
        tape.extend(field(c, inputs[i]) for c in word)
    data = ''.join(tape)
    return Row(data[::-1], 1-len(data))


def replay(program, inputs, backend="auto"):
    """Compare every marker and the final raw bit to an independent execution."""
    row = install(program, inputs)
    length = max(map(len, prime.PATTERNS))
    ray, start = 35, 10
    windows, states = [], [2]
    for index, word in program:
        for c in word:
            windows.extend((start+j, start+j-ray, 2) for j in range(length))
            start += TICKS[c]
            ray += len(field(c, 0))
            states.append(TABLE[c][inputs[index]][states[-1]])
    windows.extend((start+j, start+j-ray, 2) for j in range(length))
    engine, cells = sample(row, windows, backend)
    raw = ''.join('2' if pair[0] == '1' else pair[1] for pair in cells)
    for j, state in enumerate(states):
        if not raw.startswith(prime.PATTERNS[state], j*length):
            raise RuntimeError(("wrong marker", j, state, raw[j*length:(j+1)*length]))
    bit = int(cells[-length+2][0])
    if bit != int(states[-1] == 2):
        raise RuntimeError("incorrect raw result")
    return engine, start+2, start+2-ray, states, bit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("low", help="five destinations on zero, e.g. 01234")
    parser.add_argument("high", help="five destinations on one, e.g. 10322")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--size", action="store_true", help="compile without running")
    args = parser.parse_args()
    try:
        pair = tuple(tuple(map(int, s)) for s in (args.low, args.high))
        word = compile_pair(*pair)
    except ValueError as e:
        parser.error(str(e))
    print("program", word, "width", 36+sum(len(field(c, 0)) for c in word),
          "ticks", 12+duration(word))
    if args.size:
        return
    for b in range(2):
        engine, t, x, states, answer = replay([(0, word)], [b], args.backend)
        if states[-1] != pair[b][2]:
            raise RuntimeError("incorrect conditional transition")
        print(engine, b, "states", states, "answer", answer, "tick", t, "site", x)


if __name__ == "__main__":
    main()
