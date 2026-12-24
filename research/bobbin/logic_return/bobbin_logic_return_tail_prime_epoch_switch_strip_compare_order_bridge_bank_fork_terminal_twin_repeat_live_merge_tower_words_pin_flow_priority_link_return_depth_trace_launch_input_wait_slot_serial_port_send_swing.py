"""Check a changing comparison, a live station and high-bit reuse at every hit."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot
from research.general.orbits.orbits import sample


HEADER = 0x39D79588B3D3


def preset(x, high):
    if {x, high}-{0, 1}:
        raise ValueError("a mode and one high bit required")
    bits = ("111010010010" if x else "111010000001") + str(high ^ x)
    return slot.tape("0"*7+bits)


def flag(w):
    return not w[12] and w[19] == w[16] and w[18] != w[17] and w[18] == w[15]


def sweep(row, last):
    """Exact 59-cell moving prefix. Check every tick without a timing filter."""
    word = int(row.data[::-1], 2)
    hits = []
    for t in range(last+1):
        if word >> 13 == HEADER:
            cells = [(word >> (20-d)) & 1 for d in range(21)]
            if flag(cells):
                hits.append(t)
        word ^= (word >> 1) | (word >> 2)
    return hits


def replay(x, high, pairs=3, backend="auto"):
    if pairs < 1:
        raise ValueError("at least one pair required")
    row = preset(x, high)
    clock = [16384*m+362 for m in range(32*(pairs-1)+2)]
    hits = sweep(row, clock[-1]+6)
    if hits != [t for m, t in enumerate(clock) if m % 32 < 2]:
        raise AssertionError(("hit times", hits))
    windows = []
    for m, t in enumerate(clock):
        if m:
            prev = 8192*(2*m-1)
            windows.extend([(prev, prev-33, 7), (prev+5, prev+5-34, 1)])
        windows.extend((s, s-46, 59) for s in (t, t+4, t+6))
    name, raw = sample(row, windows, backend)
    values = iter(raw)
    states = []
    for m, t in enumerate(clock):
        c = 1
        if m:
            if next(values) != "1000000":
                raise AssertionError(("previous marker", m))
            c = int(next(values))
        start, middle, end = (next(values) for _ in range(3))
        if int(start[13:][::-1], 2) != HEADER:
            raise AssertionError(("clock", m, start))
        now, seen, done = ([0]+list(map(int, text[:20][::-1]))
                           for text in (start, middle, end))
        if now[8] != c or flag(now) != (t in hits):
            raise AssertionError(("recognition", m, c, now))
        if t not in hits:
            continue
        if now[15:17] != [x, 1] or now[8:12] != [c, 0, 1, 1]:
            raise AssertionError(("packet", m, now))
        low = now[16] ^ (c & (1-now[15]))
        if seen[16:] != [low, 0, 1, 1, high]:
            raise AssertionError(("memory", m, low, high, seen))
        states.append(2*high+low)
        high ^= low
        if done[20] != high:
            raise AssertionError(("write", m, high, done))
    if any((a+(2 if x else 1)) % 4 != b for a, b in zip(states, states[1:])):
        raise AssertionError(("count", states))
    return name, states


if __name__ == "__main__":
    for mode, value in product((0, 1), repeat=2):
        print(mode, value, replay(mode, value))
