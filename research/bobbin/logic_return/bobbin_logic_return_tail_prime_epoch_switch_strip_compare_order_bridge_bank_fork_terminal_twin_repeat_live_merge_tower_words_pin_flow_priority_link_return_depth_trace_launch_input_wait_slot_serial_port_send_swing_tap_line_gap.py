"""A mode pin selects deep reads or a repeated XOR with alternating payload."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line as line

P = 4194304


def prepare(mode, phase, tail=""):
    return line.tap.board(0, 0, 1, 0, "00000"+str(mode)+str(phase)+tail)


def controls(row, ticks):
    """Exact moving prefix, low bit at the western end."""
    if ticks < 0 or row.right != "0":
        raise ValueError("nonnegative time and an empty east required")
    word = int(row.data[::-1], 2)
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return word


def replay(mode, phase, tail="", visits=2, backend="auto"):
    if visits < 1:
        raise ValueError("positive visit count required")
    times = [P*(4*n+j) for n in range(visits) for j in (1, 2, 4)]
    windows = [window for t in times for window in line.tap.probes(t)]
    row = prepare(mode, phase, tail)
    name, raw = line.tap.sample(row, windows, backend)
    size = line.tap.WINDOW+2
    decoded = [line.decode(raw[i:i+size]) for i in range(0, len(raw), size)]
    readings = []
    for n in range(visits):
        (d, j, w, _), (e, c, v, _), (f, g, r, data) = decoded[3*n:3*n+3]
        if (d, e) != (5, 6) or (w, c) != (mode, mode):
            raise AssertionError(("relay", n, d, e, w, c))
        if (f == 7) != bool(mode):
            raise AssertionError(("mode", n, f))
        u, x = data[f:f+2]
        if mode:
            if n and (u == readings[-1][1] or g == readings[-1][3]):
                raise AssertionError(("alternation", readings, n, u, g))
        elif (f == 8) != (phase == n % 2):
            raise AssertionError(("phase", n, phase, f))
        if n and v == readings[-1][5]:
            raise AssertionError(("answer at six", n, v))
        readings.append((f, u, x, g, r, v))
    return name, readings


if __name__ == "__main__":
    if not line.tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for phase, tail in [(0, ""), (1, "1011001")]:
        for mode in (0, 1):
            print(mode, phase, tail, replay(mode, phase, tail), flush=True)
