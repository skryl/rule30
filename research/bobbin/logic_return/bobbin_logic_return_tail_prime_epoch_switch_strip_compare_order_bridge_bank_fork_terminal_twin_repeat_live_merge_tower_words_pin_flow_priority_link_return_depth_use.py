"""Follow two conditional writes chosen by the first generated record."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth as depth
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def initial(m, u, x, y, west=""):
    word = f"{y}{x}{u}{m}000000"+depth.program(0, 0).data
    return Row(west+word, -36-len(west))


def update(m, u, x, y):
    return (1-m, u^(1-m), x^u, y^m^x)


def replay(m, u, x, y, epochs=6, west="", backend="auto"):
    windows = []
    for n in range(epochs+1):
        s = 8192*n
        windows.extend((s+t, s+t-36, 4) for t in range(6))
    name, raw = sample(initial(m, u, x, y, west), windows, backend)
    obs = [[tuple(map(int, row[::-1])) for row in raw[i:i+6]]
           for i in range(0, len(raw), 6)]
    entry = m, u, x, y
    writes = []
    for n, row in enumerate(obs):
        if row[0] != entry:
            raise AssertionError(("transition", n, entry, row[0]))
        marker, payload, first, second = entry
        entry = update(*entry)
        if marker:
            if not all(bits[0] for bits in row[:4]) or row[4] != (0, payload, first, second):
                raise AssertionError(("read", n, row))
            if row[5][1:3] != (payload, first^payload):
                raise AssertionError(("first", n, row[5]))
            writes.append((n, payload, first, row[5][2]))
        else:
            t = 4*payload
            if not all(bits[1] for bits in row[:t]) or row[t][1:] != (0, first, second):
                raise AssertionError(("release", n, row))
            if row[t+1][3] != second^first:
                raise AssertionError(("second", n, row[t+1]))
    return name, writes


if __name__ == "__main__":
    for state in product((0, 1), repeat=4):
        print(state, replay(*state, west="101100011"), flush=True)
    print("blank", replay(0, 0, 0, 0, epochs=12), flush=True)
