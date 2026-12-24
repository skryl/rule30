"""Trace the first nonlinear block and an earlier two-register write."""

from dataclasses import dataclass
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay as relay


shield = relay.shield
bank = relay.bank


@dataclass(frozen=True)
class Visit:
    time: int
    pair: tuple
    old: int
    control: int
    new: int


@dataclass(frozen=True)
class Link:
    backend: str
    gate: int
    first: int
    delay: int
    exception: tuple
    sign: int
    visits: tuple


def mark(values):
    """First odd quartet with a toggle opposite a hold."""
    for i in range(16):
        quartet = values[i:i+16:4]
        if len(quartet) != 4:
            break
        if sum(quartet) % 2 and quartet[0] and not quartet[2]:
            return i
    raise ValueError("no marked phase in the window")


def trace(case, low, high, backend="auto"):
    """One unmodified trajectory, observed at two temporal offsets."""
    row, t, j, _, _ = case
    if j != 118:
        raise ValueError("the replay uses the first three taps")
    _, delay, index, sign, _ = shield.program(t)
    first = t + delay + index + 8
    k, _, safe = relay.find_gate()
    start = t+safe+(-safe % 16)
    earlier = [first+d+u for d in (0, 8, 24) for u in (0, 1)]
    windows = [(t, 1-t, 118)] + [(u, 1-u, 118) for u in earlier]
    for u in range(start, start+81):
        windows.extend(((u, 1-u, 118), (u, k-2-u, 3)))
    engine, data = bank.sample(row, windows, backend)
    if (int(data[0][29]), int(data[0][117])) != (low, high):
        raise AssertionError("initial pair")
    prefix = dict(zip(earlier, data[1:7], strict=True))
    current = data[7::2]
    targets = [tuple(map(int, x)) for x in data[8::2]]
    controls = [f[0] for f in targets]
    i = mark(controls)

    def visit(u):
        pulse, guard, old = targets[u]
        new = targets[u+1][2]
        if guard or new != (old ^ pulse):
            raise AssertionError(("write", start+u))
        pair = int(current[u][29]), int(current[u][117])
        return Visit(start+u, pair, old, pulse, new)

    records = tuple(visit(i+4*m) for m in range(16))
    for a in range(9):
        if {(*v.pair, v.old) for v in records[a:a+8]} != set(product(range(2), repeat=3)):
            raise AssertionError(("incomplete cube", a))
    quartet = records[:4]
    polarity = int(sum(v.control for v in quartet) > 2)
    special, = (v.pair for v in quartet if v.control != polarity)
    for m, v in enumerate(records):
        if current[i+4*m][:29] != current[i][:29]:
            raise AssertionError("changing lower phase")
        if v.control != polarity ^ int(v.pair == special):
            raise AssertionError(("wrong exceptional input", v))

    d = 8 if records[2].old == records[0].old else 24
    a, b = records[0], records[d//4]
    if not (a.old == b.old and a.control == 1 and b.control == 0 and a.new != b.new):
        raise AssertionError("no distinguished output")
    for u in (first, first+1):
        f, g = prefix[u], prefix[u+d]
        if f[:117] != g[:117] or f[117] == g[117]:
            raise AssertionError(("prefix", u))
    if (int(prefix[first][115]) != low ^ sign or
            int(prefix[first+1][117]) != int(prefix[first][117]) ^ (low ^ sign)):
        raise AssertionError("first update")
    for u in range(i+1):
        if current[u][:117] != current[u+d][:117] or current[u][117] == current[u+d][117]:
            raise AssertionError(("later prefix", u))
    return Link(engine, k, first, d, special, polarity, records)


if __name__ == "__main__":
    for low, high in relay.PAIRS:
        link = trace(relay.inputs(low, high, counts=True), low, high)
        v = link.visits[0]
        print(f"{link.backend} {low}{high}, ray 118 at {link.first}, "
              f"ray {link.gate} at {v.time}, delay {link.delay}, "
              f"control {link.sign} XOR [pair={link.exception}]")
        print("  " + " ".join(f"{a}{b}{r.old}->{r.new}"
                              for r in link.visits[:8] for a, b in (r.pair,)))
