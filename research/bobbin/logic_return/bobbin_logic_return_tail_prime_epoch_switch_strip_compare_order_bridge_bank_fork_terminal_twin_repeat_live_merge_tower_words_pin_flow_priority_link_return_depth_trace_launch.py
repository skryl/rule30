"""Detect launches by local patterns and terminate each read at its first low."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth as memory
from research.general.orbits.orbits import sample

PATTERN = "1100000001000"


def replay(count=8, horizon=24, backend="auto"):
    if count < 1 or horizon < 1:
        raise ValueError("positive count and sample horizon required")
    row = memory.program(0, 0)
    starts = [(t, t-26, 13) for t in range(8192*count+1)]
    name, words = sample(row, starts, backend)
    hits = [t for t, bits in enumerate(words) if bits == PATTERN]
    if hits != list(range(0, 8192*count+1, 8192)):
        raise AssertionError(("header", hits))
    width = 2*horizon+3
    probes = []
    for s in hits:
        probes.append((s, s-26-width, width))
        probes.extend((s+t, s-t-29, 6) for t in range(horizon+3))
    _, records = sample(row, probes, backend)
    size = horizon+4
    rows = []
    for i, s in enumerate(hits):
        west, *trace = records[size*i:size*(i+1)]
        t = next((j for j, u in enumerate(trace) if u[3:5] != "11"), None)
        if s == 0:
            if t is not None:
                raise AssertionError(("origin", t))
            continue
        if t is None or t > horizon:
            raise ValueError("increase replay horizon")
        before, middle, after = trace[t:t+3]
        phase = int(before[4] == "0")
        d = 2*t-phase
        cells = west[::-1]
        if cells.index("1")+1 != d:
            raise AssertionError(("nearest", s, d, cells))
        u, x = map(int, cells[d:d+2])
        raw = before[1+phase:4+phase]
        if raw != f"{x^(t%2)}{u^(t%2)}0":
            raise AssertionError(("read", s, t, d, raw))
        y, z, c = map(int, middle[2+phase:5+phase])
        final = int(after[4+phase])
        if z != x^u or c != int(phase == u^(t%2)) or final != y^(z|c):
            raise AssertionError(("gates", s, t, before, middle, after))
        rows.append((s, t, d, u, x, y, z, c, final))
    return name, rows


if __name__ == "__main__":
    engine, events = replay(16)
    print(engine, "start delay depth U X Y first comparison second")
    for record in events:
        print(*record)
