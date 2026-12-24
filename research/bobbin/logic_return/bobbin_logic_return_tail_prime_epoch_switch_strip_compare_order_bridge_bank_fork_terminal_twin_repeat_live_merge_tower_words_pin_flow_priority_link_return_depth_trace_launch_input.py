"""Compare opposite literal payloads and follow the unedited generated branch."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch as launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def packet(d, bit):
    return Row(str(bit)+"1"+"0"*(d-1)+launch.memory.program(0, 0).data, -27-d)


def pair(k, d, width=48, backend="auto"):
    if d < 1 or d+1 >= width or k < 0:
        raise ValueError("positive depth and sufficient width required")
    p = 8192 << k
    t = (d+1)//2
    result = []
    trajectories = []
    for bit in range(2):
        row = packet(d, bit)
        probes = [(s, s-27-d, 1) for s in range(p)]
        probes += [(p, p-26-width, width), (p, p-26, 13)]
        probes.extend((p+j, p-j-26, 2) for j in range(width//2+1))
        name, trace = sample(row, probes, backend)
        trajectories.append(trace[:p])
        cells, header, *reads = trace[p:]
        if header != launch.PATTERN:
            raise AssertionError(("clock", header))
        if "1" not in cells:
            raise ValueError("increase the next-address sample width")
        picked = cells[::-1].index("1")+1
        if picked <= d:
            raise AssertionError(("not deeper", k, d, picked))
        falling = next(i for i, x in enumerate(reads) if x != "11")
        if picked != 2*falling-int(reads[falling][-1] == "0"):
            raise AssertionError(("selection", picked, falling))
        comparator = int(trace[t+1])
        if comparator != int(d%2 == bit ^ (t%2)):
            raise AssertionError(("compare", k, d, bit, comparator))
        result.append((bit, comparator, picked))
    if any(a == b for a, b in zip(*trajectories, strict=True)):
        raise AssertionError(("payload path", k, d))
    if sum(picked == d+1 for _, _, picked in result) != 1:
        raise AssertionError(("branch", k, d, result))
    return name, result


def generated(count=8, backend="auto"):
    name, rows = launch.replay(2*count, backend=backend)
    decisions = []
    for current, future in zip(rows[::2], rows[1::2], strict=True):
        s, t, d, u, x, _, answer, comparison, _ = current
        _, delay, chosen, new, *_ = future
        if (t, d, x) != (4, 7, 0) or comparison != u:
            raise AssertionError(("source", current))
        if comparison:
            if (chosen, new) != (8, answer):
                raise AssertionError(("next", current, future))
        elif chosen < 10:
            raise AssertionError(("skip", current, future))
        decisions.append((s, comparison, chosen, delay))
    return name, decisions


if __name__ == "__main__":
    for k, d in enumerate((7, 8, 10, 12, 14)):
        print((k, d), pair(k, d), flush=True)
    print("generated", generated(), flush=True)
