"""Exact light-cone replay of a generated marker, payload, and comparison."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return as controller
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def program(a, b):
    return Row(controller.load(a, b, 1, 0, 0, 0)[3:], -26)


def replay(a, b, k, epochs=4, width=48, backend="auto"):
    if k < 0 or epochs < 1 or width < 2:
        raise ValueError("need a nonnegative rank, one epoch and two cells")
    period = 8192 << k
    count = (width+1)//2+2
    windows = []
    for n in range(epochs+1):
        s = period*n
        windows.append((s, s-26-width, width))
        windows.extend((s+t, s-t-27, 4) for t in range(count))
    name, raw = sample(program(a, b), windows, backend)
    trace = [raw[i:i+count+1] for i in range(0, len(raw), count+1)]
    first = trace[1][0][::-1]
    if "1" not in first[:-1]:
        raise ValueError("increase the observed memory width")
    d = first.index("1")+1
    if not k < d <= 2*period:
        raise AssertionError(("depth", k, d))
    lag, phase = (d+1)//2, d%2
    payloads = []
    for n, (western, *reads) in enumerate(trace):
        col = western[::-1]
        if "1" in col[:d-1] or col[d-1] != str(n%2):
            raise AssertionError(("record", n, d, col[:d]))
        if any(cells[1:3] != "11" for cells in reads[:lag]):
            raise AssertionError(("premature", n, reads[:lag]))
        if not n%4 and reads[lag][1:3] != "11":
            raise AssertionError(("idle", n, reads[lag]))
        if reads[lag][1+phase] != str(1-n%2):
            raise AssertionError(("marker", n, reads[lag]))
        if n%2:
            payload = int(col[d])
            incoming = payload ^ (lag%2)
            copied = reads[lag][phase:phase+3]
            if copied != f"{incoming}0{1-phase}":
                raise AssertionError(("incoming", n, copied))
            if reads[lag+1][phase+2] != str(int(phase == incoming)):
                raise AssertionError(("compare", n, reads[lag+1]))
            payloads.append(payload)
    return name, (d, lag, payloads)


if __name__ == "__main__":
    for a, b in product((0, 1), repeat=2):
        for k in range(4):
            print((a, b, k), replay(a, b, k), flush=True)
