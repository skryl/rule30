"""Replay the outgoing comparison, collision and two subsequent remote writes."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot
from research.general.orbits.orbits import sample


def transmit(v, data, delay, epoch, backend):
    if v not in (0, 1) or len(data) < 3 or set(data)-{0, 1}:
        raise ValueError("need a control and at least three literal destination bits")
    if epoch < 2 or delay < 1:
        raise ValueError("need a positive transit and an earlier launch")
    m = 8
    h = m+2*delay
    width = h+len(data)-1
    bits = "0"*7+str(v)+"0"*(2*delay-1)+"".join(map(str, data))
    row = slot.tape(bits)
    reset = 8192*epoch
    read = reset-8192
    probes = [(read+j, read-26-j, 2) for j in range(5)]
    probes.extend((t, t-26-m, 1) for t in range(read+5, reset))
    probes.extend((t, t-26-width, width) for t in range(reset, reset+h//2+1))
    name, raw = sample(row, probes, backend)
    if raw[:4] != ["11"]*4 or raw[4][1] != "0":
        raise AssertionError(("earlier read", raw[:5]))
    path = "".join(raw[5:8192])
    if int(path[0]) != v:
        raise AssertionError(("comparison", v, path[:10]))
    frames = [[0]+list(map(int, a[::-1])) for a in raw[8192:]]
    if frames[0][1:] != list(map(int, bits)):
        raise AssertionError(("return", bits, frames[0]))
    b, u, x = data[:3]
    for t in range(delay):
        if frames[t][m+2*t] != v or frames[t][h] != b:
            raise AssertionError(("in flight", t, v, data, frames[t]))
    target = b ^ v
    if frames[delay][h:] != [target, *data[1:]]:
        raise AssertionError(("collision", data, frames[delay]))
    out = x ^ (u | target)
    if frames[delay+1][h+2] != out:
        raise AssertionError(("next", out, frames[delay+1]))
    last = None
    if len(data) >= 5:
        y, z = data[3:5]
        last = z ^ ((x ^ out) & (x == y))
        if frames[delay+2][h+4] != last:
            raise AssertionError(("last", last, frames[delay+2]))
    chosen = None
    for t, cells in enumerate(frames[1:], 1):
        west, east = cells[2*t], cells[2*t-1]
        if not (west and east):
            chosen = 2*t-int(not east)
            break
    if chosen != (m if v else h if b else None):
        raise AssertionError(("address through target", v, b, chosen))
    return name, path, (chosen, target, out, last)


def pair(data, delay=2, epoch=32, backend="auto"):
    name, a, first = transmit(0, data, delay, epoch, backend)
    _, b, second = transmit(1, data, delay, epoch, backend)
    if any(x == y for x, y in zip(a, b, strict=True)):
        raise AssertionError("opposite comparisons merged")
    return name, first, second


def table(width, delay, epoch, backend="auto"):
    results = [pair(bits, delay, epoch, backend) for bits in product((0, 1), repeat=width)]
    return results[0][0], 2*len(results), tuple(
        sum(a[i] != b[i] for _, a, b in results) for i in range(1, 4)
    )


if __name__ == "__main__":
    for n in (32, 64):
        print("three bits", n, table(3, 2, n), flush=True)
    print("five bits", 1024, table(5, 8, 1024), flush=True)
