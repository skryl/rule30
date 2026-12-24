"""Replay consecutive conditional writes at the same physical site."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth as memory
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def initial(a, b, d, pins, west=""):
    word = west+"".join(map(str, pins[::-1]))+"0"*d+memory.program(a, b).data
    return Row(word, -26-d-3-len(west))


def visit(a, b, k, d, pins, count, west="", backend="auto"):
    row = initial(a, b, d, pins, west)
    lag = (d+1)//2
    windows = []
    for n in range(count):
        s = (8192 << k)*(2*n+1)
        j = s-lag-26+d%2
        windows.append((s, s-26-d-3, 4))
        windows.extend((s+t, s+t-26-d, 1) for t in range(lag))
        windows.extend((s+lag+t, j-2, 3) for t in range(3))
    name, trace = sample(row, windows, backend)
    decisions = []
    for i in range(0, len(trace), lag+4):
        record = trace[i]
        prior = trace[i+1:i+lag+1]
        before, at, after = trace[i+lag+1:i+lag+4]
        _, x, u, m = map(int, record)
        if m != 1 or any(bit != "1" for bit in prior):
            raise AssertionError(("marker", d, pins, record, prior))
        if before != f"{x^(lag%2)}{u^(lag%2)}0":
            raise AssertionError(("read", d, pins, record, before))
        y, first, guard = map(int, at)
        if first != x^u or guard != (d%2 == u^(lag%2)):
            raise AssertionError(("first", d, pins, before, at))
        result = int(after[1])
        if result != (1-y if guard else y^first):
            raise AssertionError(("second", d, pins, at, after))
        decisions.append((guard, first, y))
    return name, decisions


def complete(a, b, k, d, count=2, west="", backend="auto"):
    rows = []
    for pins in product((0, 1), repeat=3):
        name, decisions = visit(a, b, k, d, pins, count, west, backend)
        rows.append(decisions)
    counts = [len(set(states)) for states in zip(*rows)]
    if counts != [8]*count:
        raise AssertionError(("missing branches", counts))
    return name, counts


if __name__ == "__main__":
    for a, b, depths in [(0, 0, [7, 8, 10]), (1, 1, [4, 6, 8])]:
        for k, d in enumerate(depths):
            print((a, b, k, d), complete(a, b, k, d, west="100111"), flush=True)
    print("original", visit(0, 0, 0, 7, (0, 0, 0), 6), flush=True)
