"""A conditional write at the fastest edge feeds the next packet stream."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe as pipe
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire as wire
from research.general.orbits.orbits import suffix


def board(h, e, x, y, c, a, program):
    if h < 0 or {c, a}-{0, 1}:
        raise ValueError("expected a nonnegative index and literal bits")
    raw = (0, c, 1, 0, 0, 0, 1, a)+pipe.codes(program)[0]
    return wire.board(64*h+63, e, x, y, raw)


def replay(e, x, y, c, a, program=(), offset=0, backend="auto"):
    if offset < 0:
        raise ValueError("negative spacing offset")
    m = len(program)
    h = (1 << (4*m))*(offset+1)-1
    t = 512*(h+1)
    d = 2*t-2
    row = board(h, e, x, y, c, a, program)
    reads = [(u, -48-u, 2) for u in range(1, 1+(4 if e else t-1))]
    gates = [(t, -50-t, 3), (t+1, -49-t, 1)]
    carry = [(t+2*i, -56-t-4*m+2*i, 1+4*(m-i)) for i in range(m+1)]
    windows = reads + [gates[0], carry[0], gates[1]] + carry[1:]
    sample = suffix if backend == "python" else wire.tap.sample
    name, raw = sample(row, windows, backend)
    if raw[len(reads)-1] != "01" or any(s != "11" for s in raw[:len(reads)-1]):
        raise AssertionError(("wrong first marker", e, d))
    after = raw[len(reads):]
    r, s, u = map(int, after[0][::-1])
    if (r, s, u) != (x ^ y, e & x, c) or int(after[2]) != c ^ (r | s):
        raise AssertionError(("front gate", after[:3]))
    stages = pipe.codes(program)
    signal = a ^ ((e & x) & (y == c))
    values = [signal]
    for i, physical in enumerate([after[1]]+after[3:]):
        if tuple(map(int, physical[::-1])) != (signal,)+stages[i]:
            raise AssertionError(("payload or comparison", i, physical, signal, stages[i]))
        if i < m:
            v, j, k, old = program[i]
            signal = old ^ ((v | signal) & (j == k))
            values.append(signal)
    return name, d, values


if __name__ == "__main__":
    if not wire.tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for stream in ((), ((0, 1, 1, 1),)):
        for bits in product((0, 1), repeat=5):
            name, d, values = replay(*bits, stream)
        print(name, d, "all 32 inputs", flush=True)
    stream = ((0, 1, 1, 1), (0, 0, 0, 1))
    for condition in (0, 1):
        traces = [replay(e, 1, 1, condition, 0, stream) for e in (0, 1)]
        if any((x ^ y) != condition for x, y in zip(traces[0][2], traces[1][2])):
            raise AssertionError("lost conditional dependence")
        print("condition", condition, traces, flush=True)
