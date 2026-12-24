"""Read schedules, computed gate returns and depth-nine routing."""

from bisect import bisect_right
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait as waits
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def tape(bits):
    if set(bits) - {"0", "1"}:
        raise ValueError("the western extension must be binary")
    return Row(bits[::-1]+waits.choices.launch.memory.program(0, 0).data,
               -26-len(bits))


def reads(bits, count, width=24, backend="auto"):
    if count < 1 or width < 1:
        raise ValueError("positive launch count and depth required")
    probes = []
    ticks = (width+1)//2 + 2
    for n in range(count):
        s = 8192*n
        probes.append((s, s-27-width, width+1))
        probes.extend((s+j, s-26-j, 3) for j in range(ticks))
    name, raw = sample(tape(bits), probes, backend)
    data = []
    for i in range(0, len(raw), ticks+1):
        memory = raw[i][::-1]
        cells = raw[i+1:i+1+ticks]
        if "1" not in memory[:width]:
            data.append((None, None))
            continue
        d = memory.index("1")+1
        j = next(k for k, word in enumerate(cells) if word[:2] != "11")
        if d != 2*j-int(cells[j][1] == "0"):
            raise AssertionError(("marker", bits, i, memory, j))
        c = int(cells[j+1][1+d%2])
        if c != int((int(memory[d]) ^ (j%2)) == d%2):
            raise AssertionError(("comparison", bits, i, memory, c))
        data.append((d, c))
    return name, data


def schedules(count, width, backend="auto"):
    """Sample the generated ranks first, then independently vary the payload."""
    name, seed = reads("", count, backend=backend)
    ranks = [seed[1 << k][0] for k in range(count.bit_length()-1)]
    if not ranks or None in ranks or width >= ranks[-1]:
        raise ValueError("sample more launches or fewer test addresses")
    results = []
    for d in range(1, width+1):
        k = bisect_right(ranks, d)
        stride = 1 << k
        changes = []
        for bit in ("0", "1"):
            _, data = reads("0"*(d-1)+"1"+bit+"01101", count, backend=backend)
            hits = [(n, c) for n, (e, c) in enumerate(data) if e == d]
            if [n for n, _ in hits] != list(range(0, count, stride)):
                raise AssertionError(("return", d, bit, hits))
            if d not in ranks and any(e is None or e > d for e, c in data):
                raise AssertionError(("cap", d, bit, data))
            delta = hits[0][1] ^ hits[1][1]
            if any(c != (hits[0][1] ^ ((i%2)*delta)) for i, (_, c) in enumerate(hits)):
                raise AssertionError(("change", d, bit, hits))
            if d in ranks and delta != int(d+1 == ranks[k]):
                raise AssertionError(("gap", d, bit, ranks, delta))
            changes.append(delta)
        if changes[0] != changes[1]:
            raise AssertionError(("literal input", d, changes))
        results.append((d, stride, changes[0]))
    return name, ranks, results


def routes(count=8, backend="auto"):
    if count < 4:
        raise ValueError("observe at least four launches")
    result = []
    for u, x, y in product(range(2), repeat=3):
        bits = "0000000"+str(u)+str(x)+str(y)+"1011"
        name, data = reads(bits, count, backend=backend)
        cap = bool(x ^ u)
        if (any(d == 9 for d, _ in data) != cap
                or any(d is None or d > 9 for d, _ in data) == cap):
            raise AssertionError(("addresses", u, x, y, data))
        if any(c != int(cap) for d, c in data if d == 8):
            raise AssertionError(("decision", u, x, y, data))
        result.append((bits[7:10], cap, [d for d, _ in data[:4]]))
    return name, result


if __name__ == "__main__":
    print("schedules", schedules(16, 9), flush=True)
    print("routes", routes(), flush=True)
