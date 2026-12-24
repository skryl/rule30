"""Look for recurring groups of disjoint, identical physical writes."""

from collections import defaultdict

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow as flow
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def cycle(h, start, width, ticks, backend):
    """Keep complete prefixes through the last target, including the clock."""
    _, (lower,) = sample(Row("11"), [(start, -start, h)], backend)
    if (h, start) == (8, 64) and lower != "11001000":
        raise AssertionError("nine-site seed")
    windows = [(t, -t, h+width) for t in range(ticks+1)]
    name, a = sample(Row(lower+"0"), windows, backend)
    _, b = sample(Row(lower+"1"), windows, backend)
    seen = {}
    rows = [[], []]
    for t, pair in enumerate(zip(a, b)):
        for bits, column in zip(pair, rows):
            column.append(int(bits[h-2:][::-1], 2))
        if pair in seen:
            first = seen[pair]
            return name, first, t-first, rows
        seen[pair] = t
    raise AssertionError("no joint prefix return in this finite search")


def candidate(a, b, mask, margin):
    """For each pair of raw triples take the earliest available next gate."""
    choices = defaultdict(list)
    mask &= -1 << margin
    while mask:
        i = (mask & -mask).bit_length()-1
        mask &= mask-1
        key = ((a >> i) & 7, (b >> i) & 7)
        slots = choices[key]
        if not slots or slots[-1]+4 <= i:
            slots.append(i)
    return max(choices.items(), key=lambda item: len(item[1]), default=(None, []))


def replay(h=8, start=64, width=1024, ticks=4096, margin=16, backend="auto"):
    name, first, period, (x, y) = cycle(h, start, width, ticks, backend)
    if any((x[t] ^ y[t]) & 7 != 4 for t in range(len(x))):
        raise AssertionError("source")
    best = None
    masks = list(flow.events(x, y))
    for t in range(first, first+period):
        key, slots = candidate(x[t], y[t], masks[t], margin)
        if slots and (best is None or len(slots) > len(best[2])):
            best = t, key, slots
    if best is None:
        raise AssertionError("no separated receivers")
    t, (a, b), slots = best
    old = (a >> 2) & 1
    pol = (x[t+1] >> (slots[0]+2)) & 1
    for i in slots:
        for v, (cells, signature) in enumerate(((x, a), (y, b))):
            if ((cells[t] >> i) & 7) != signature or signature >> 2 != old:
                raise AssertionError(("input", t, i, v))
            if (cells[t+1] >> (i+2)) & 1 != pol ^ v:
                raise AssertionError(("output", t, i, v))
    return name, first, period, t, (a, b), old, pol, [h+i for i in slots]


if __name__ == "__main__":
    for width in (128, 512, 1024, 2048):
        *info, slots = replay(width=width, ticks=2*width+128)
        print(width, *info, len(slots), slots[:8], slots[-1], flush=True)
