"""Earlier numerical address choices from the 0x2473 register orbit."""

from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


G = 53207
H = 58286
PINS = (G-2, G-5, H-1, H-2)


@lru_cache(maxsize=1)
def preparation(backend="auto"):
    """Take a fixed finite prefix once, before any inputs are set."""
    seed = Row(f"{0x2473:b}"[::-1])
    windows = [(t, -t, 87868) for t in (176768, 176784, 176800)]
    _, (x, y, z) = sample(seed, windows, backend)
    if x[:-1] != y[:-1] or x[-1] == y[-1] or x != z:
        raise AssertionError("prefix return")
    return x


def target(a, b, c, d):
    return 183184 if a | b else 229338 if c & d else 87867


def decision(word, backend="auto"):
    a, b, c, d = word
    row = route.place(preparation(backend), PINS, word)
    _, (second, first) = sample(row, [(3, H+1-3, 1), (11, G+1-11, 1)], backend)
    if int(second) != (c & d) or int(first) != 1-(a | b):
        raise AssertionError(("gates", word, first, second))
    j = target(*word)
    tick = (2*(j-G)+271)//16*16
    return j, route.tap(row, j, tick, backend)


def single(site, backend="auto"):
    j = {G+1: 183184, H+1: 229338}[site]
    row = route.place(preparation(backend), [site], [1])
    return j, route.tap(row, j, 2*j+512, backend)


if __name__ == "__main__":
    for pin in (G+1, H+1):
        print("single", pin, single(pin), flush=True)
    for bits in product(range(2), repeat=4):
        print(bits, decision(bits), flush=True)
