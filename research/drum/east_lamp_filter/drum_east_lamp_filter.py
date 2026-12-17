"""Monitor changing sets of four states using one fixed local Rule 30 predicate."""
from argparse import ArgumentParser
from functools import lru_cache

from research.drum.east_lamp_double.drum_east_lamp_double import EXTRA, program as suffix
from research.drum.east_lamp_logic.drum_east_lamp_logic import pair_programs
from research.drum.east_lamp_reader.drum_east_lamp_reader import path
from research.drum.east_lamp_transducer.drum_east_lamp_transducer import install as compile_row, step
from research.general.orbits.orbits import sample

FRONT = f"{9938641800340:045b}"[::-1]
XOR = f"{23943106602816:045b}"[::-1]
XNOR = f"{5846753954726:045b}"[::-1]


def read(window):
    """One event test independent of input, mask, transition tables and tick."""
    if len(window) != 125 or set(window) - set("01"):
        raise ValueError("expected a 125-cell neighborhood")
    z = window[38:]
    if window.startswith(FRONT):
        return z[86] == "0" and (z[46] == "1" or z[76] == "0")
    if window.startswith(XOR):
        return z[76] == "0" or z[81] == "1"
    return window.startswith(XNOR)


@lru_cache(maxsize=16)
def order(mask):
    if not isinstance(mask, int) or mask not in range(16):
        raise ValueError("expected a four-bit set of states")
    ranked = sorted(range(4), key=lambda i: not ((mask >> i) & 1))
    return tuple(ranked.index(i) for i in range(4))


def quiet(instruction):
    if instruction == 6:
        return (16, 1)
    if instruction == 9:
        return (32, 1)
    return instruction


def boot(mask):
    rank = order(mask)
    low = sum((q >> 1) << i for i, q in enumerate(rank))
    high = sum((q & 1) << i for i, q in enumerate(rank))
    return (12,)*8+tuple(map(quiet, pair_programs()[low, high]))


def display(mask):
    return (12, (16, 0), (16, 1), 6, 9)[mask.bit_count()]


def adjust(mask, next_mask, d, mapping):
    if not isinstance(mapping, int) or mapping not in range(256):
        raise ValueError("expected a four-state map")
    rank, target = order(mask), order(next_mask)
    gate = (12, 12, 6, 6, 9)[mask.bit_count()]
    table = 0
    for i, q in enumerate(rank):
        z = step((6, 9)[d], step(gate, q))
        value = target[(mapping >> (2*i)) & 3]
        table |= value << (2*z)
    return table


def program(mask, next_mask=None, low=None, high=None):
    if next_mask is None:
        return boot(mask)
    lo = adjust(mask, next_mask, 0, low)
    hi = adjust(mask, next_mask, 1, high)
    return (display(mask), 32)+tuple(map(quiet, suffix(lo, hi)))


def install(data, maps, masks, a=0, b=0, backend="auto", right="0"):
    masks = tuple(masks)+(0,)
    if len(masks) != len(data)+1:
        raise ValueError("expected a mask for each input")
    stages = ((masks[0],),)+tuple((masks[j], masks[j+1], *pair)
                                for j, pair in enumerate(maps))
    return compile_row("0"+data, stages, a, b, backend, right, compiler=program,
                       slots=11, extra=EXTRA, display=True)


def replay(data, maps, masks, a=0, b=0, backend="auto", right="0"):
    row, through, literals = install(data, maps, masks, a, b, backend, right)
    windows = [(t, path(t)-38, 125) for t in range(through+1)]
    name, samples = sample(row, windows, backend)
    hits = tuple(t for t, z in enumerate(samples) if read(z))
    q = 2*a+b
    expected = []
    for j, (d, pair, mask) in enumerate(zip(map(int, data), maps, masks)):
        if literals[-161026-137940*j] != d:
            raise AssertionError(("literal", j, d))
        if (mask >> q) & 1:
            expected.append(101627+94380*j)
        q = (pair[d] >> (2*q)) & 3
    if hits != tuple(expected):
        raise AssertionError(("all-tick events", hits, expected))
    return name, through, hits


def diagnostic(data, maps, masks, j, a=0, b=0, backend="auto", right="0"):
    """Compare one singleton event under a flip of its second live port."""
    if not 0 <= j < len(data) or masks[j].bit_count() != 1:
        raise ValueError("expected the index of a singleton mask")
    row, _, _ = install(data, maps, masks, a, b, backend, right)
    first, second, tick = 87672+94380*j, 96252+94380*j, 101627+94380*j
    windows = [(first, path(first)+517, 1), (second, path(second)+517, 1),
               (tick, path(tick)-38, 125)]
    change = second, path(second)+517
    q = 2*a+b
    for i in range(j):
        q = (maps[i][int(data[i])] >> (2*q)) & 3
    expected = order(masks[j])[q]
    results = []
    for edit in (False, True):
        _, (x, y, view) = sample(row, windows, backend, flip=change if edit else None)
        # The sampler changes a port after measuring it.
        result = read(view)
        if int(x+y, 2) != expected or result != ((expected ^ edit) == 0):
            raise AssertionError(("one-site comparison", x, y, expected, edit, result))
        results.append(result)
    return change, tick, tuple(results)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("masks", help="one hex digit per input, low bit corresponds to state 00")
    parser.add_argument("--low", type=lambda x: int(x, 16), default=0)
    parser.add_argument("--high", type=lambda x: int(x, 16), default=0x1e)
    parser.add_argument("--a", type=int, choices=(0, 1), default=0)
    parser.add_argument("--b", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    tables = ((args.low, args.high),)*len(args.data)
    impl, final, events = replay(args.data, tables, tuple(int(x, 16) for x in args.masks),
                                 args.a, args.b, args.backend)
    print(impl, "through tick", final, "hits", events)
