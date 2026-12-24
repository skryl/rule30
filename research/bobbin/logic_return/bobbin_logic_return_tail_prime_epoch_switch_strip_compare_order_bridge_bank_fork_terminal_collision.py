"""A five-cell packet reaches an independently computed AND and writes it twice."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal as terminal
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST = 482603
TARGET = 603583


def patch(a, b, c, d, e, f):
    bits = terminal.preparation()[WEST:TARGET+1]
    pins = tuple(j-WEST for j in terminal.PINS)
    row = terminal.place(bits, pins, (a, b, c, d))
    if e not in (0, 1) or f not in (0, 1):
        raise ValueError("binary command")
    return Row(str(f)+str(e)+row.data[2:], start=WEST)


def states(a, b, c, d, e, f):
    s = c & d
    q = a if b else s
    return ((1-a, 0, 1-s), (a ^ b, b, a ^ s),
            (f ^ b, e ^ (a & b), q), (f ^ b ^ (e | q),))


def replay(pins, backend="auto"):
    row = patch(*pins)
    # The first and last complete periods of the storage interval.
    dates = [*range(8, 24), *range(60471, 60487)]
    windows = [(t, TARGET-t, 1) for t in dates]
    windows += [(t, TARGET-t-2, 3) for t in range(60487, 60490)]
    windows += [(60490, TARGET-60490, 1)]
    name, data = sample(row, windows, backend)
    s = pins[2] & pins[3]
    for tick, cell in zip(dates, data):
        tone = (0x39a8 >> ((tick+1) % 16)) & 1
        if int(cell) != tone ^ s:
            raise AssertionError(("storage", pins, tick))
    actual = tuple(tuple(map(int, cells)) for cells in data[-4:])
    if actual != states(*pins):
        raise AssertionError(("contact", pins, actual))
    return name, actual


if __name__ == "__main__":
    total = 0
    for word in product(range(2), repeat=6):
        engine, values = replay(word)
        if word[-2:] == (0, 1):
            print(word[:4], engine, values, flush=True)
        total += 1
    print(total, "cases")
