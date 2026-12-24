"""A common physical gate schedule for either output of the remote source."""

from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank as bank


@lru_cache(maxsize=8)
def program(t):
    """Select a phase before choosing or evaluating the incoming value."""
    j, phase, _ = bank.schedule(t, (), 128)
    k = bank.locate(1)
    period = 8
    wait = period*(k-1)
    known = list(bank.reference(k, wait+period))
    high = 0
    for x in known[wait:]:
        high |= x
    guard = next(i for i in range(j, k) if not (high >> (i-1)) & 1)
    gate = guard+1
    delay = wait + period*(guard-j)
    v = list(bank.reference(k, phase+delay+4+period))
    label = v[phase] >> (j-1) & 1

    def signals(q):
        start = phase+4*(label ^ q)+delay
        return tuple(v[start+i] >> (gate-3) & 1 for i in range(period))

    records = signals(0), signals(1)
    index = max(i for i in range(period) if records[0][i] != records[1][i])
    return gate, delay, index, records[0][index], records


def replay(case, value, visits=16, backend="auto"):
    """Verify every intervening write, including the unselected clock phases."""
    row, t, j, _, _ = case
    if j != 30 or visits < 2:
        raise ValueError("expected rank zero and at least two visits")
    k, delay, offset, sign, signals = program(t)
    s = t + delay
    windows = [(t, j-t, 2)] + [(u, k-2-u, 3) for u in range(s, s+8*visits+1)]
    name, data = bank.sample(row, windows, backend)
    if data[0] != f"{value}1":
        raise AssertionError(("initial contact", t, data[0]))
    frames = [tuple(map(int, f)) for f in data[1:]]
    states = []
    for i, (pulse, guard, old) in enumerate(frames[:-1]):
        new = frames[i+1][-1]
        if guard or pulse != signals[value][i % 8] or new != (old ^ pulse):
            raise AssertionError(("gate", s+i))
        if i >= 8 and frames[i-8][-1] == old:
            raise AssertionError(("no complement", s+i))
        if i % 8 == offset:
            if new != (old ^ value ^ sign):
                raise AssertionError(("decision", s+i))
            states.append((old, new))
    return name, s+offset, tuple(states)


if __name__ == "__main__":
    for a, b in ((2, 1), (1, 2)):
        case = bank.comparison(a, b)
        name, u, states = replay(case, int(a <= b))
        print(f"{name} {a}<={b} loaded at {case[1]}, ray 118 from {u} every 8, "
              f"first four writes {states[:4]}")
    for bit in (0, 1):
        case = bank.direct(bit)
        name, u, states = replay(case, bit)
        print(f"{name} pin {bit} loaded at {case[1]}, ray 118 from {u} every 8, "
              f"first four writes {states[:4]}")
