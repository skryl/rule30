"""Independently replay direct tape launches and a two-station zero test."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot
from research.general.orbits.orbits import sample


def packet(x, y):
    return f"{x}{y}{x ^ y}{x}{y}"


def station(c, x, y, delay=4):
    if (set((c, x, y))-{0, 1}) or delay < 4 or delay % 4:
        raise ValueError("a bit triple and a positive multiple of four required")
    return f"{c}011"+"0"*(2*delay-5)+packet(x, y)


def probe(t, d, size):
    # Raw depth d is the rightmost bit of the requested window.
    return (t, t-26-d-size+1, size)


def recurring(c, x, y, epochs=(64, 128), backend="auto"):
    if not epochs or epochs[0] <= 0 or any(a >= b for a, b in zip(epochs, epochs[1:])):
        raise ValueError("increasing positive epochs required")
    tape = station(c, x, y)
    row = slot.tape("0"*7+tape)
    windows = []
    for n in epochs:
        reset = 8192*n
        windows.extend([probe(reset-8192, 1, 7), probe(reset-8192+5, 8, 1),
                        probe(reset, 8, 12), probe(reset+4, 16, 4)])
    name, raw = sample(row, windows, backend)
    expected = str(y ^ (c & (1-x)))
    for i in range(len(epochs)):
        cells = [s[::-1] for s in raw[4*i:4*i+4]]
        if cells != ["0000001", str(c), tape, expected+"011"]:
            raise AssertionError(("recurrence", epochs[i], c, x, y, cells))
    return name, int(expected)


def guarded(c, x, z, backend="auto"):
    # Start at tick zero to avoid the enormous return period at width 8204.
    tail = station(0, 0, z)
    tape = station(c, x, 0, 4096)+tail[4:]
    row = slot.tape("0"*7+tape)
    h = 8+2*4096
    windows = [probe(0, h-1, 2), probe(0, h+7, 5), probe(4096, h, 12),
               probe(4100, h+8, 4)]
    name, raw = sample(row, windows, backend)
    cells = [s[::-1] for s in raw]
    enable = c & (1-x)
    if cells != [f"{x}0", packet(0, z), station(enable, 0, z), f"{z ^ enable}011"]:
        raise AssertionError(("guarded toggle", c, x, z, cells))
    return name, enable, z ^ enable


if __name__ == "__main__":
    for f in (recurring, guarded):
        rows = [f(*p) for p in product((0, 1), repeat=3)]
        print(f.__name__, rows[0][0], [r[1:] for r in rows])
