"""Independent replay for a two-input gate on seven initial cells."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_fanout as fan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def seed(a, b):
    return Row(f"11010{a}{b}")


def run(width=512, ticks=1024, backend="auto"):
    """Follow all four literal assignments without any further edits."""
    if width < 48 or ticks < 48:
        raise ValueError("use at least 48 sites and ticks")
    windows = [(t, -t, width) for t in range(ticks+1)]
    columns = []
    for a, b in product((0, 1), repeat=2):
        name, cells = sample(seed(a, b), windows, backend)
        data = [int(bits[::-1], 2) for bits in cells]
        q = (1-a) & b
        if data[2] >> 7 & 1 != 1-q:
            raise AssertionError(("gate", a, b))
        for u in range(33, len(data), 4):
            if (data[u] >> 29) & 1 != q ^ ((u-33)//4 & 1):
                raise AssertionError(("storage", a, b, u))
        columns.append(data)
    seen = {}
    for t, group in enumerate(zip(*columns)):
        x, y, z, w = group
        expected = min(width, 2*t+3)
        if ((x ^ z) | (x ^ w)) & ((1 << expected)-1):
            raise AssertionError(("boundary", t))
        if group in seen:
            first = seen[group]
            return name, first, t-first, columns
        seen[group] = t
    raise AssertionError("no joint return in the selected window")


def replay(width=512, ticks=1024, backend="auto"):
    name, first, period, rows = run(width, ticks, backend)
    x, y, _, _ = rows
    candidates = {}
    for t in range(first, first+period):
        mask = ((x[t+1] ^ y[t+1]) & ~(x[t] ^ y[t])) >> 2
        for polarity in (0, 1):
            filtered = mask & ((x[t+1] >> 2) if polarity else ~(x[t+1] >> 2))
            controls, offsets = fan.candidate(x[t], y[t], filtered, 30)
            if offsets and (polarity not in candidates or len(candidates[polarity][2]) < len(offsets)):
                candidates[polarity] = t, controls, [i+2 for i in offsets]
    for pol, (t, pair, sites) in candidates.items():
        old = pair[0] >> 2
        for (a, b), line in zip(product((0, 1), repeat=2), rows):
            q = (1-a) & b
            for j in sites:
                if (line[t] >> (j-2)) & 7 != pair[q] or (line[t] >> j) & 1 != old:
                    raise AssertionError(("same input", pol, t, a, b, j))
                if (line[t+1] >> j) & 1 != pol ^ q:
                    raise AssertionError(("output", pol, t, a, b, j))
    return name, first, period, candidates


PORTS = (93, 105, 130, 134, 150, 162, 177, 188, 226, 294, 303, 335, 370)


def recurring(backend="auto"):
    """Use three initial suffixes. Every visit uses the same incoming bit."""
    rows = 0
    for a, b in product((0, 1), repeat=2):
        q = (1-a) & b
        for suffix in ("", "1"*360, "10110"*72):
            initial = Row(f"11010{a}{b}" + "0"*23 + suffix)
            windows = [(33, -4, 1)]
            for n in range(8):
                t = 3384+4*n
                windows.append((t, 29-t, 1))
                windows += [(t, j-2-t, 3) for j in PORTS]
                windows += [(t+1, j-1-t, 1) for j in PORTS]
            name, cells = sample(initial, windows, backend)
            if int(cells[0]) != q:
                raise AssertionError(("first", a, b))
            for n in range(8):
                control = q ^ (1-n%2)
                block = 1 + 27*n
                expected = [str(control)] + [str(control)+"01"]*13 + [str(1-control)]*13
                if cells[block:block+27] != expected:
                    raise AssertionError(("receiver", a, b, n))
            rows += 1
    return name, rows


if __name__ == "__main__":
    print("recurring", recurring(), flush=True)
    for width in (96, 256, 512, 1024, 2048):
        name, first, period, groups = replay(width, width*2+64)
        print(width, name, first, period, flush=True)
        for pol, (t, pair, sites) in groups.items():
            print("  ", pol, t, pair, len(sites), sites, flush=True)
