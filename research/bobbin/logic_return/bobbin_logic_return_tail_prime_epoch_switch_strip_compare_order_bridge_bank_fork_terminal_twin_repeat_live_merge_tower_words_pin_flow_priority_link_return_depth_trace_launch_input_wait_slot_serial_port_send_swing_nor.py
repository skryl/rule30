"""Replay three simultaneous cells, two NOR writes and the next read."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing as swing
from research.general.orbits.orbits import sample


def prepare(w, k, b):
    if {w, k, b}-{0, 1}:
        raise ValueError("three binary inputs required")
    adjusted = k ^ (1-w)
    bits = "0000000111010000001"+f"{w}{adjusted}{b ^ adjusted}"
    return swing.slot.tape(bits)


def decode(row, control):
    bits = list(map(int, row[::-1]))
    return (bits[control-16], *bits[4:])


def replay(w, k, b, pairs=3, backend="auto"):
    if pairs < 1:
        raise ValueError("at least one pair required")
    row = prepare(w, k, b)
    hits = swing.sweep(swing.preset(0, w), 524288*(pairs-1)+16746)
    if len(hits) != 2*pairs:
        raise AssertionError(("clock", hits))
    windows = [(t+u, t+u-48, 7) for t in hits for u in (4, 2244, 6556)]
    name, samples = sample(row, windows, backend)
    expect = 0, w, k, b
    count, targets = [], []
    for i in range(len(hits)):
        p, q, r = samples[3*i:3*i+3]
        current, mid, end = decode(p, 16), decode(q, 19), decode(r, 16)
        if current != expect:
            raise AssertionError(("return", i, current, expect))
        v, w, k, b = current
        if mid != (1-v, w ^ v, k ^ int(not (v or w)), b):
            raise AssertionError(("first", i, current, mid))
        f, w1, k1, b1 = mid
        if end != (1-f, w1, k1, b1 ^ int(not (f or k1))):
            raise AssertionError(("second", i, mid, end))
        count.append(v + 2*w + 4*k1)
        targets.append(b)
        expect = 1-end[0], *end[1:]
    if any((a+1) % 8 != d for a, d in zip(count, count[1:])):
        raise AssertionError(("count", count))
    return name, count, targets


if __name__ == "__main__":
    for data in product((0, 1), repeat=3):
        print(data, replay(*data), flush=True)
