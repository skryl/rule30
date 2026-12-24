"""Two independent XOR inputs return together as packet control."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span_sweep as sweep
from research.general.orbits.orbits import suffix

tap = sweep.span.tap
pipe = sweep.pipe
T = 8388608


def board(u, v, raw=()):
    return tap.board(0, 0, 1, 0, "00001"+str(u)+str(v)+"".join(map(str, raw)))


def replay(u, v, raw, rounds=2, backend="auto"):
    if rounds < 1 or not raw or len(raw) % 4:
        raise ValueError("provide complete packets and a positive visit count")
    row = board(u, v, raw)
    size = len(raw)//4
    windows = []
    for n in range(rounds):
        t = 2*T*n
        windows.extend(tap.probes(t))
        windows.extend((sweep.window(t+T, size), sweep.window(t+T+2, size)))
    name, rows = suffix(row, windows, backend)
    answers = []
    for n in range(rounds):
        j = n*(tap.WINDOW+4)
        _, read = tap.scan(rows[j:j+tap.WINDOW+2])
        d, first, old, response = read
        expected = v ^ (n % 2)
        if (d, first, old, response) != (6, u, expected, u ^ expected):
            raise AssertionError(("lower XOR", n, read))
        a, b = map(sweep.span.read, rows[j+tap.WINDOW+2:j+tap.WINDOW+4])
        control = (0, 0, u, response)
        if a[:4] != control:
            raise AssertionError(("returned controls", a[:4], control))
        p = sweep.decode(a[4:])
        revised = sweep.decode(b[4:])
        if sweep.sweep(control, p) != revised:
            raise AssertionError(("sweep changed", n, p, revised))
        answers.append((first, old, response))
    return name, answers


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    raw = pipe.codes(pipe.PACKETS)[0]
    for u, v in product((0, 1), repeat=2):
        print(u, v, replay(u, v, raw, rounds=4), flush=True)
