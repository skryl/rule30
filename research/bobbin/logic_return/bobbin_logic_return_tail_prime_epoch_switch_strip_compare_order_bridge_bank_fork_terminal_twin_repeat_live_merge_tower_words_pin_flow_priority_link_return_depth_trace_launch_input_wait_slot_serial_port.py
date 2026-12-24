"""Replay the moving comparison and two-tick write at a serial contact."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot
from research.general.orbits.orbits import sample


def action(bits, n, d, backend="auto"):
    """Audit an indicated physical contact. The launch index is for the replay."""
    if n < 2 or d < 2:
        raise ValueError("need a previous launch and at least two eastern sites")
    s = 8192*n
    t = (d+1)//2
    probes = [(8192*j, 8192*j-26-d, d) for j in range(1, n)]
    probes.extend((s+i, s-26-i, 2) for i in range(t+1))
    probes.extend((s+t+j, s+t+j-26-d-4, 7) for j in range(4))
    name, values = sample(slot.tape(bits), probes, backend)
    history, pair = values[:n-1], values[n-1:-4]
    if any("1" not in row for row in history) or not any(
            row == "1"+"0"*(d-1) for row in history):
        raise AssertionError(("maximum", bits, n, d))
    if any(row != "11" for row in pair[:-1]) or (d%2 == 0 and pair[-1][1] != "1"):
        raise AssertionError(("premature fall", d, pair))

    frames = values[-4:]
    control = int(frames[0][4])
    if control != int(pair[-1][d%2]):
        raise AssertionError(("control", bits, pair[-1], frames[0]))
    u, x, y, z = map(int, frames[0][:4][::-1])
    release = next(j+1 for j in range(3) if frames[j][5] == "0")
    new_u = int(frames[release][3])
    new_z = int(frames[2][0])
    if (new_u, new_z) != (u ^ control, z ^ ((u | control) & (x == y))):
        raise AssertionError(("write", d, n, frames))
    if (new_u == u) != (pair[-1][d%2] == "0"):
        raise AssertionError(("alarm", d, pair, frames))
    return name, control, (u, x, y, z), release, new_u, new_z


def table(d, k, control, repeat=False, backend="auto"):
    if k < 1 or control not in (0, 1) or repeat and control:
        raise ValueError("positive rank, repeat only a held branch")
    n = 2 << k
    base = "0"*(d-1)+str(1-control)
    records = {}
    for raw in product("01", repeat=4):
        bits = base+"".join(raw)
        row = action(bits, n, d, backend)
        if row[1] != control or row[2] in records:
            raise AssertionError(("control or duplicate", bits, row))
        records[row[2]] = row
        if repeat and action(bits, n+(8 << k), d, backend) != row:
            raise AssertionError(("return", d, bits, row))
    return row[0], len(records), sorted({r[3] for r in records.values()}), sum(
        r[2][3] != r[-1] for r in records.values())


if __name__ == "__main__":
    print("held", table(9, 2, 0, repeat=True), flush=True)
    print("passed", table(10, 2, 1), flush=True)
    for k, d, e in ((2, 9, 10), (3, 11, 12), (4, 13, 14)):
        print("one pin", action("0"*(d-1)+"1", 2 << k, d), flush=True)
        print("blank", action("", 2 << k, e), flush=True)
