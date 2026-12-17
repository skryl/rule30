"""Observe old state, current input and new state of a four-state Lamp machine."""
from argparse import ArgumentParser
from functools import lru_cache

from research.drum.east_lamp_double.drum_east_lamp_double import EXTRA, program as suffix
from research.drum.east_lamp_reader.drum_east_lamp_reader import path
from research.drum.east_lamp_transducer.drum_east_lamp_transducer import install as compile_row, read as state
from research.general.orbits.orbits import sample


@lru_cache(maxsize=512)
def adjusted(d, mapping):
    """The two display instructions are reversible for fixed d."""
    if not isinstance(mapping, int) or mapping not in range(256):
        raise ValueError("expected a four-state map packed into eight bits")
    table = 0
    for i in range(4):
        a, b = divmod(i, 2)
        x = a ^ (b & d)
        y = b ^ x ^ d
        table |= ((mapping >> (2*i)) & 3) << (2*(2*x+y))
    return table


def program(low, high):
    return (16, 32)+suffix(adjusted(0, low), adjusted(1, high))


def install(data, maps, a=0, b=0, backend="auto", right="0"):
    return compile_row(data, maps, a, b, backend, right, compiler=program, slots=11,
                       extra=EXTRA, display=True)


MARKER = f"{9938641800340:045b}"[::-1]


def read(window):
    """The input and both live state bits occupy three raw sites in this window."""
    if len(window) != 125 or set(window) - set("01"):
        raise ValueError("expected a 125-cell neighborhood")
    if not window.startswith(MARKER):
        return None
    return tuple(int(window[38+i]) for i in (46, 86, 76))


def replay(data, maps, a=0, b=0, backend="auto", right="0"):
    row, through, literals = install(data, maps, a, b, backend, right)
    windows = [(t, path(t)-38, 125) for t in range(through+1)]
    name, samples = sample(row, windows, backend)
    inputs = tuple((t, q) for t, z in enumerate(samples) if (q := read(z)) is not None)
    outputs = tuple((t, q) for t, z in enumerate(samples) if (q := state(z[:120])) is not None)
    before = []
    after = []
    for j, (d, pair) in enumerate(zip(map(int, data), maps)):
        if literals[-23086-137940*j] != d:
            raise AssertionError(("literal", j, d))
        before.append((7247+94380*j, (d, a, b)))
        a, b = divmod((pair[d] >> (2*(2*a+b))) & 3, 2)
        after.append((93047+94380*j, (a, b)))
    if inputs != tuple(before) or outputs != tuple(after):
        raise AssertionError(("all-tick readout", inputs, outputs, before, after))
    return name, through, inputs, outputs


def diagnostic(data, maps, j, a=0, b=0, backend="auto", right="0"):
    """Observe each later input and result after flipping one generated port."""
    if j < 0 or j+1 >= len(data):
        raise ValueError("expected a group with at least one successor")
    row, _, _ = install(data, maps, a, b, backend, right)
    dates = [u+94380*i for i in range(len(data)) for u in (7247, 93047)]
    windows = [(t, path(t)-38, 125) for t in dates]
    tick = 96252+94380*j
    change = tick, path(tick)+517
    results = []
    for edit in (False, True):
        _, samples = sample(row, windows, backend, flip=change if edit else None)
        q = 2*a+b
        pairs = []
        for i, (d, choices) in enumerate(zip(map(int, data), maps)):
            before = read(samples[2*i])
            after = state(samples[2*i+1][:120])
            if before != (d, *divmod(q, 2)):
                raise AssertionError(("old state", i, before, d, q))
            q = choices[d] >> (2*q) & 3
            if after != divmod(q, 2):
                raise AssertionError(("new state", i, after, q))
            pairs.append((before, after))
            if edit and i == j:
                q ^= 1
        results.append(tuple(pairs))
    return change, *results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("--low", type=lambda x: int(x, 16), default=0)
    parser.add_argument("--high", type=lambda x: int(x, 16), default=0x1e)
    parser.add_argument("--a", type=int, choices=(0, 1), default=0)
    parser.add_argument("--b", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    tables = ((args.low, args.high),)*len(args.data)
    impl, final, seen, written = replay(args.data, tables, args.a, args.b, args.backend)
    print(impl, "through tick", final)
    for (u, (bit, *old)), (v, new) in zip(seen, written):
        print("tick", u, "input", bit, "state", *old, "tick", v, "state", *new)
