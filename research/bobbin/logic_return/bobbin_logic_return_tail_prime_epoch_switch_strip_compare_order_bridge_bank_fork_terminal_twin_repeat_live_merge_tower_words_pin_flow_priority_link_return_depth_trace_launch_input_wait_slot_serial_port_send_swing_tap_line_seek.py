"""A deep raw XOR starts a stream of uncorrected packet writes."""

from itertools import product
from random import Random

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe as pipe
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap


def board(d, x, y, raw):
    if d < 2 or {x, y}-{0, 1}:
        raise ValueError("marker after the header and binary inputs required")
    rear = "0"*(d-2)+"1"+str(x)+str(y)+"".join(map(str, raw))
    return tap.board(0, 0, 1, 0, rear)


def launch(d, x, y, raw):
    hit = (d+1)//2
    size = len(raw)
    return (board(d, x, y, raw), hit,
            [(t, -48-t, 2) for t in range(1, hit+1)],
            lambda t, i: (t, t-48-d-2-size, 1+size-4*i))


def check_read(d, rows):
    if any(pair != "11" for pair in rows[:-1]) or rows[-1] == "11":
        raise AssertionError("wrong first departure")
    if 2*len(rows)-(1-int(rows[-1][1])) != d:
        raise AssertionError("wrong address")


def replay(d, x, y, program, backend="auto"):
    stages = pipe.codes(program)
    row, hit, sensors, window = launch(d, x, y, stages[0])
    t = hit+1
    if t % (2 << len(stages[0])):
        raise ValueError("delay must be a multiple of twice 2 to the data width")
    reads = [window(t+2*i, i) for i in range(len(stages))]
    name, outputs = tap.sample(row, sensors+reads, backend)
    check_read(d, outputs[:hit])
    carry = x ^ y
    trace = [carry]
    for i, raw in enumerate(outputs[hit:]):
        if tuple(map(int, raw[::-1])) != (carry,)+stages[i]:
            raise AssertionError(("carry or suffix", i, raw, carry, stages[i]))
        if i < len(program):
            u, a, b, c = program[i]
            carry = c ^ ((u | carry) & (a == b))
            trace.append(carry)
    return name, trace


def single(d, x, y, a, b, backend="auto"):
    row, hit, sensors, window = launch(d, x, y, (a, b))
    if (hit+1) % 8:
        raise ValueError("unaligned first two cells")
    name, rows = tap.sample(row, sensors+[window(hit+1, 0), window(hit+2, 0)], backend)
    check_read(d, rows[:hit])
    r = x ^ y
    if tuple(map(int, rows[-2][::-1])) != (r, a, b) or int(rows[-1][0]) != b ^ (a | r):
        raise AssertionError((d, x, y, a, b, rows[-2:]))
    return name


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for d in (13, 14, 29, 30):
        for bits in product((0, 1), repeat=4):
            name = single(d, *bits)
    print(name, "64 short cases", flush=True)
    random = Random(3024)
    for d, m in ((61, 1), (1022, 2), (16381, 3), (262142, 4)):
        packets = tuple(random.choice(pipe.PACKETS) for _ in range(m))
        for x, y in product((0, 1), repeat=2):
            print(d, m, x, y, replay(d, x, y, packets), flush=True)
    packets = tuple((0, i%2, i%2, int(c)) for i, c in enumerate("1101"))
    traces = []
    for bit in (0, 1):
        name, trace = replay(262141, bit, 0, packets)
        traces.append(trace)
    if any(a == b for a, b in zip(*traces)):
        raise AssertionError("lost carry dependence")
    print(name, "one changed operand", traces)
