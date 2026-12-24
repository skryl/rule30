"""A rank signal enables a repeated gate and chooses the nearest marker."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap

BASE = 2097152


def board(d, bits):
    if d < 5 or len(bits) != 4:
        raise ValueError("four literal bits at depth five or more required")
    return tap.board(0, 0, 1, 0, "0"*(d-2)+"".join(map(str, bits)))


def gate(t, d):
    return t, t-48-d-3, 4


def read(data):
    return tuple(map(int, data[::-1]))


def check(x, y):
    e, a, b, z = x
    if y != (e, a, b, z ^ (e & (a == b))):
        raise AssertionError(("gate", x, y))


def replay(i, j, d, bits=(0, 0, 0, 0), visits=1, backend="auto"):
    if (i, j, d) not in ((0, 1, 5), (0, 3, 8), (2, 3, 8)) or visits < 1:
        raise ValueError("unsupported example")
    row = board(d, bits)
    p, q = BASE << i, BASE << j
    delay = {0: 2, 2: 4}[i]
    windows = set()
    for n in range(visits):
        t = q*(n+1)
        for s in (q*n+p, t-p):
            windows.add((s+delay, s+delay-48-d, 1))
            windows.update(tap.probes(s))
        windows.update(tap.probes(t))
        windows.update((gate(t, d), gate(t+2, d)))
    windows = sorted(windows)
    name, raw = tap.sample(row, windows, backend)
    samples = dict(zip(windows, raw))

    def scan(s):
        return tap.scan([samples[x] for x in tap.probes(s)])[1]

    events, signs = [], set()
    for n in range(visits):
        t = q*(n+1)
        sensed = []
        for s in (q*n+p, t-p):
            location, _, _, w = scan(s)
            if location != {0: 1, 2: 6}[i]:
                raise AssertionError(("lower read", location))
            sensed.append(int(samples[(s+delay, s+delay-48-d, 1)]))
            if i == 2 and sensed[-1] != w:
                raise AssertionError("wrong depth-six XOR")
        k, _, _, _ = scan(t)
        x, y = read(samples[gate(t, d)]), read(samples[gate(t+2, d)])
        check(x, y)
        e = x[0]
        if k < d or (k == d) != bool(e):
            raise AssertionError(("nearest", d, k, x))
        signs.add(tuple(c ^ e for c in sensed))
        if n and events[-1][0][0] == e:
            raise AssertionError("enable did not alternate")
        events.append((x, y[-1], k))
    if len(signs) != 1 or (i == 2 and signs != {(0, 0)}):
        raise AssertionError(signs)
    return name, events, signs.pop()


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    states, masks = set(), set()
    for bits in product((0, 1), repeat=4):
        name, events, sign = replay(0, 1, 5, bits)
        states.add(events[0][0])
        masks.add(sign)
    if len(states) != 16 or len(masks) != 1:
        raise AssertionError((states, masks))
    print(name, len(states), "states", masks, flush=True)
    for i in (0, 2):
        print(i, replay(i, 3, 8, visits=2), flush=True)
