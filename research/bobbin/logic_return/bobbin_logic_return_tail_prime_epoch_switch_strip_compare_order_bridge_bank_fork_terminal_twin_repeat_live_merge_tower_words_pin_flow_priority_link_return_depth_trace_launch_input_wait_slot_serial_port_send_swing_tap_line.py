"""Two successive choices from computed cells in one Rule 30 history."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap

DEPTH = 5
BLOCK = 8*tap.PERIOD


def prepare(u, x, y, d=DEPTH):
    if d < 1:
        raise ValueError("positive depth required")
    return tap.board(0, 0, 1, 0, "0"*(d-1)+str(u)+str(x)+str(y))


def decode(rows):
    control, (d, u, x, result) = tap.scan(rows)
    time = (d+1)//2+1
    command = int(rows[time][3+d%2])
    data = tuple(map(int, rows[0][:-len(tap.HEADER)][::-1]))[3:]
    if not control[2] or result != (x ^ u):
        raise AssertionError((control, result, d, x, u))
    return d, command, result, data


def replay(u, x, y, backend="auto"):
    windows = [window for t in (BLOCK, 2*BLOCK, 4*BLOCK) for window in tap.probes(t)]
    name, rows = tap.sample(prepare(u, x, y), windows, backend)
    width = tap.WINDOW+2
    (d, c, w, _), (e, cn, wn, data), (f, _, _, _) = [
        decode(rows[i:i+width]) for i in range(0, len(rows), width)
    ]
    p, q, v = data[d:d+3]
    if d != DEPTH or e <= d or (e == d+1) != bool(p) or (e == d+2) != (not p and q):
        raise AssertionError(("address", d, e, p, q))
    masks = {"first": c ^ p, f"second({c})": w ^ q}
    if p:
        if wn != (v ^ q) or f <= e:
            raise AssertionError(("relay", e, f, wn, v, q))
        masks.update(command=w ^ cn, later=w ^ int(f == d+2))
    return name, (c, w, v), (e, f), masks


def table():
    triples, masks, cases = set(), {}, []
    for pins in product((0, 1), repeat=3):
        name, triple, addresses, local = replay(*pins)
        for key, value in local.items():
            if masks.setdefault(key, value) != value:
                raise AssertionError(("mask", pins, key, value, masks))
        print(name, pins, triple, addresses, flush=True)
        triples.add(triple)
        cases.append((pins, triple, addresses))
    if len(triples) != 8 or len(masks) != 5:
        raise AssertionError((triples, masks))
    return masks, cases


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for these three-launch traces")
    print("masks", table()[0])
