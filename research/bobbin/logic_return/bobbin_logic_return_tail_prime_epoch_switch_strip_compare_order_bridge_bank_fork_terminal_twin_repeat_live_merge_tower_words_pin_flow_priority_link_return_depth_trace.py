"""The complete finite words of a two-cell receiver on one orbit."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth as memory
from research.general.orbits.orbits import sample


def windows(a, b, height, width=40, backend="auto"):
    """Get both receiver cells on every tick and the two western inputs."""
    if height < 1 or width < 2:
        raise ValueError("positive height and at least two memory cells required")
    length = width//2+2
    probes = []
    for n in range(2**height+1):
        s = 8192*n
        probes.append((s, s-26-width, width))
        probes.extend((s+t, s-t-28, 4) for t in range(length-1))
    name, raw = sample(memory.program(a, b), probes, backend)
    traces = [raw[i:i+length] for i in range(0, len(raw), length)]
    depths = []
    for k in range(height+1):
        word = traces[2**k][0][::-1]
        if "1" not in word:
            raise ValueError("increase memory width")
        d = word.index("1")+1
        if depths and d <= depths[-1]:
            raise AssertionError(("depth", k, depths, d))
        depths.append(d)
    return name, depths, [row[1:] for row in traces]


def bits(trace, depths):
    values = decisions = 0
    for i, d in enumerate(depths):
        t, j = (d+1)//2, d%2+2
        values |= int(trace[t][j]) << i
        decisions |= int(trace[t][j] != trace[t-1][j-1]) << i
    return values, decisions


def replay(a, b, height, width=40, backend="auto"):
    name, depths, traces = windows(a, b, height, width, backend)
    words = [bits(row, depths[:-1]) for row in traces]
    for k, d in enumerate(depths):
        t, j, stride = (d+1)//2, d%2+2, 1 << k
        for earlier, later in zip(traces, traces[stride:]):
            p = earlier[t-1][j-2:j+1]
            q = later[t-1][j-2:j+1]
            if p[0] == q[0] or p[1:] != q[1:] or earlier[t][j] == later[t][j]:
                raise AssertionError(("gate", k, p, q))
    for k in range(1, height+1):
        size = 1 << k
        for col in (0, 1):
            for i in range(len(traces)-size+1):
                if len({row[col] % size for row in words[i:i+size]}) != size:
                    raise AssertionError(("word", k, col, i))
    for t in range((depths[-1]+1)//2):
        count = sum(d <= 2*t for d in depths)
        prefix = [tuple(bits[2:] for bits in row[:t+1]) for row in traces]
        for i, x in enumerate(prefix):
            for j, y in enumerate(prefix):
                if (x == y) != ((i-j) % (1 << count) == 0):
                    raise AssertionError(("window", t, i, j))
    return name, depths, words


if __name__ == "__main__":
    for a, b in product((0, 1), repeat=2):
        print((a, b), replay(a, b, 4), flush=True)
