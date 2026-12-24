"""A finite raw row feeds one comparison packet forever."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap


def board(u, e, x, y):
    return tap.board(0, 0, 1, 0, "00000"+str(u)+str(e)+"000001"+str(x)+str(y))


def replay(u, e, x, y, packets, backend="auto"):
    if packets < 1:
        raise ValueError("positive packet count required")
    row = board(u, e, x, y)
    times = [6+2*i for i in range(packets+1)]
    windows = [(t, -64-t, 9) for t in times]
    name, samples = tap.sample(row, windows, backend)
    carry = e & x & y
    stored = (50, 200, 100, 222)[2*x+y]
    output = []
    for i, raw in enumerate(samples):
        stream = tuple(map(int, raw[::-1]))
        if int(raw[:-1], 2) != stored or stream[0] != carry:
            raise AssertionError(("moving supply", i, raw, stored, carry))
        u1, a, b, c = stream[1:5]
        if (u1, a, b, c) != (0, int(x == y), x, y):
            raise AssertionError(("comparison", i, stream))
        if i % 2 == 0 and carry != e & x & y:
            raise AssertionError(("four-tick output", i, carry))
        output.append(carry)
        carry = c ^ ((u1 | carry) & (a == b))
    return name, output


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for pins in product((0, 1), repeat=4):
        name, outputs = replay(*pins, 4096)
        print(name, pins, outputs[:8], outputs[-1], flush=True)
