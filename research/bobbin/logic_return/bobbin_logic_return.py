"""A fixed pulse port on a two-phase program store for the original Bobbin."""
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    SOURCE, State, scan, steer,
)

CELL = ('0000121112021000222200022200102111122220',
        '0000112111122211201102221222111122200020')
SWAP = str.maketrans("12", "21")
SLOTS = tuple('0'*i + '1' + '0'*(4-i) for i in range(5))
PORT = 23


def bank(state):
    return ''.join(CELL[int(bit)] for bit in steer(*state))


def page(x, y, odd=False, pulse=False):
    """Program the two alternatives. The release command has absolute phase 3."""
    digits = '00000' + bank(x) + bank(y).translate(SWAP)
    if odd:
        digits = digits.translate(SWAP)
    word = ''.join(SLOTS[int(i)] for i in digits)
    return word[:PORT] + str(int(bool(pulse))) + word[PORT+1:]


def sweep(t, word):
    new = ''.join(SOURCE.rules[(t+i) % 5] for i, b in enumerate(word) if b == '1')
    return t+len(word), new


def replay(word, rounds):
    """Literal source sweeps. The queue alone determines all operations."""
    t = 0
    for _ in range(rounds):
        t, word = sweep(t, word)
    return t, word


def program(x, y, depth):
    """A self-contained phase selector. The same page follows every prefix."""
    if depth < 0:
        raise ValueError('expected a nonnegative depth')
    trigger = '3'
    for _ in range(depth):
        trigger = trigger.replace('3', '333033')
    return ''.join(SLOTS[int(i)] for i in trigger) + page(x, y)


def main():
    x, y = State(1, ()), State(0, (1, 2))
    for odd in (False, True):
        word = page(x, y, odd)
        assert replay(word, 2) == (2*len(word), word)
        t, out = replay(page(x, y, odd, True), 6)
        state = scan(t, out)
        assert state == (y if odd else x)
        print(f'Phase {int(odd)}, {len(word)} bits, pulse at {PORT}, '
              f'after {t} commands {state}')


if __name__ == '__main__':
    main()
