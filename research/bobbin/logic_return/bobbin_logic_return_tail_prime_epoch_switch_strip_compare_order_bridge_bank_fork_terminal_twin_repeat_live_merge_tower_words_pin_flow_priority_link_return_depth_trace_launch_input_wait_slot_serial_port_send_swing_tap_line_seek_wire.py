"""A remote literal Toffoli with a simultaneous independent XOR."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap


def board(k, e, x, y, tail):
    if k < 0 or {e, x, y}-{0, 1}:
        raise ValueError("expected a nonnegative spacing index and binary inputs")
    d = 16*k+14
    front = "000000"+str(e)+"0"*(d-9)
    return tap.board(0, 0, 1, 0, front+"1"+str(x)+str(y)+"".join(map(str, tail)))


def replay(k, e, x, y, a, b, tail=(), backend="auto"):
    d = 16*k+14
    addr = 8 if e else d
    t = 8*k+8
    sensors = [(u, -48-u, 2) for u in range(1, addr//2+1)]
    gates = [(t, -50-t, 3), (t+1, -49-t, 1)]
    row = board(k, e, x, y, (a, b)+tuple(tail))
    name, rows = tap.sample(row, sensors+gates, backend)
    if any(pair != "11" for pair in rows[:-3]) or rows[-3] != "01":
        raise AssertionError(("wrong departure", addr, rows[-3]))
    r, s, saved = map(int, rows[-2][::-1])
    target = int(rows[-1])
    if (r, s, saved) != (x ^ y, a ^ (e & x), b) or target != b ^ (r | s):
        raise AssertionError(("wrong outputs", k, (e, x, y, a, b), r, s, saved, target))
    return name, addr, (r, s, saved, target)


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for k in (0, 1, 63, 1023):
        for bits in product((0, 1), repeat=5):
            name, *_ = replay(k, *bits)
        print(name, 16*k+14, "all 32 inputs", flush=True)
    for e in (0, 1):
        print(262142, e, replay(16383, e, 1, 1, 0, 0), flush=True)
