"""Replay a live selector between independent stored bits K and B."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor as relay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def preset(w, k, b, c):
    if c not in (0, 1):
        raise ValueError("a binary fourth operand required")
    row = relay.prepare(w, k, b)
    return Row(str(c ^ b)+row.data, row.start-1)


def read(raw):
    cells = list(map(int, raw[::-1]))
    return (cells[0], *cells[4:])


def replay(w, k, b, c, pairs=4, backend="auto"):
    if pairs < 1:
        raise ValueError("at least one pair required")
    row = preset(w, k, b, c)
    starts = [524288*n+362 for n in range(pairs+1)]
    probes = []
    for t in starts[:-1]:
        for f in (t, t+16384):
            probes.extend([(f+4, f+4-49, 8), (f+8580, f+8580-49, 1)])
    due = starts[-1]+4
    if pairs == 4:
        probes.append((2097152, 2097152-49, 62))
    probes.append((due, due-49, 8))
    name, rows = sample(row, probes, backend)
    visits, expected = [], (0, w, k, b, c)
    for n in range(pairs):
        a, u, d, v = rows[4*n:4*n+4]
        first, second = read(a), read(d)
        if first != expected:
            raise AssertionError(("read", n, first, expected))
        _, w, k, b, c = first
        visits.append(first[1:])
        next_k = k ^ (1-w)
        if int(u) != (c ^ (w | b)) or second != (1, w, next_k, b, int(u)):
            raise AssertionError(("first write and return", first, u, second))
        out = c ^ (1-(k if w else b))
        if int(v) != out or out != (int(u) ^ ((1-w) | next_k)):
            raise AssertionError(("selector", first, second, v))
        expected = (0, 1-w, next_k, b ^ k ^ w, out)
    if read(rows[-1]) != expected:
        raise AssertionError(("last return", expected, read(rows[-1])))
    if pairs == 4 and rows[-2] != str(1-int(row.data[0]))+row.data[1:]:
        raise AssertionError("expected a one-cell complement on the raw prefix")
    return name, visits+[expected[1:]]


if __name__ == "__main__":
    for data in product((0, 1), repeat=4):
        print(data, replay(*data), flush=True)
