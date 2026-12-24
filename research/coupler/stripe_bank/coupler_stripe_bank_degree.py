"""Current-bit controls on three moving rays. No cell interventions."""
from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import (
    bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross as cross,
)
from research.coupler.stripe_bank.coupler_stripe_bank_window import Row, bank, sample

TAPS = (30, 118, 214124)
TRIPLES = tuple(product(range(2), repeat=3))


@lru_cache(maxsize=1)
def prefixes():
    """Read the four phase-zero preparations from the periodic lower columns."""
    columns = cross.board()
    if len(columns) != TAPS[2] or columns[-1] or cross.BASE % 4:
        raise AssertionError("unexpected guard or clock phase")
    bits = ["".join("1" if (v >> d) & 1 else "0" for v in columns[1:])
            for d in range(0, 16, 4)]
    table = {(int(w[29]), int(w[117])): w for w in bits}
    if len(table) != 4:
        raise AssertionError("incomplete four-phase table")
    return table


def load(a, b, e):
    """Encode three independently chosen bits on a common periodic exterior."""
    if (a, b, e) not in TRIPLES:
        raise ValueError("expected three bits")
    return Row(prefixes()[a, b]+str(e)+"1", 1, left=bank.WEST)


def extract(row, start, ticks, backend="auto"):
    """Read control, guard and current value at all taps."""
    windows = [(t, j-t-2, 3) for t in range(start, start+ticks+1) for j in TAPS]
    engine, data = sample(row, windows, backend)
    states, controls = [], []
    for t in range(ticks+1):
        triple = data[3*t:3*t+3]
        if any(block[1] != "0" for block in triple):
            raise AssertionError(("guard", start+t))
        states.append(tuple(int(block[2]) for block in triple))
        controls.append(tuple(int(block[0]) for block in triple))
        if t and states[-1] != tuple(x ^ y for x, y in zip(states[-2], controls[-2])):
            raise AssertionError(("write", start+t))
    return engine, states, controls


def frames(bits, ticks, backend="auto"):
    engine, states, controls = extract(load(*bits), 0, ticks, backend)
    if states[0] != bits:
        raise AssertionError(("load", bits, states[0]))
    return engine, states, controls


def replay(ticks=36, backend="auto"):
    """Build tables from the live inputs. Strings use lexicographic order."""
    if ticks < 32:
        raise ValueError("need a full cycle")
    traces = [frames(bits, ticks, backend) for bits in TRIPLES]
    tables = {}
    for t in range(ticks+1):
        if {states[t] for _, states, _ in traces} != set(TRIPLES):
            raise AssertionError(("lost a state", t))
        for n in range(3):
            for delay in (1, 4):
                if t+delay > ticks:
                    continue
                answers = {}
                for _, states, inputs in traces:
                    lower = states[t][:n]
                    value = states[t][n] ^ states[t+delay][n]
                    if delay == 1 and value != inputs[t][n]:
                        raise AssertionError(("input pin", t, n))
                    if value != answers.setdefault(lower, value):
                        raise AssertionError(("dependence on other bits", n, t))
                table = "".join(str(answers[w]) for w in product(range(2), repeat=n))
                key = (n, t % 4, delay)
                if tables.setdefault(key, table) != table:
                    raise AssertionError(("phase drift", key))
                if delay == 4 and table.count("1") % 2 != 1:
                    raise AssertionError(("four steps", key))
    for n in range(3):
        if sum(tables[n, d, 1].count("1") for d in range(4)) % 2 != 1:
            raise AssertionError(("one tick", n))
    for _, states, _ in traces:
        for start in range(ticks-27):
            if set(states[start:start+32:4]) != set(TRIPLES):
                raise AssertionError(("missing state in sweep", start))
    return traces[0][0], tables


def tower(row, start, backend="auto"):
    """Read 64 ticks on a single orbit and compare all eight stride parities."""
    engine, states, controls = extract(row, start, 63, backend)
    data = {}
    for d in range(4):
        series = states[d::4]
        if set(series[:8]) != set(TRIPLES) or series[:8] != series[8:]:
            raise AssertionError(("sweep", start+d))
        for n in range(3):
            for k in range(9):
                answers = {}
                for j, state in enumerate(series[:8]):
                    change = (controls[d+4*j][n] if k == 0 else
                              state[n] ^ series[j+k][n])
                    if change != answers.setdefault(state[:n], change):
                        raise AssertionError(("upper dependence", d, n, k))
                table = "".join(str(answers[w]) for w in product(range(2), repeat=n))
                if k and table.count("1") % 2 != k % 2:
                    raise AssertionError(("coefficient", d, n, k))
                data[n, d, 4*k if k else 1] = table
    for n in range(3):
        if sum(data[n, d, 1].count("1") for d in range(4)) % 2 != 1:
            raise AssertionError(("missing phase", n))
    return engine, states[:32:4], data


if __name__ == "__main__":
    name, report = replay()
    print(name, "all eight rows, ticks 0 through 36")
    for n, tap in enumerate(TAPS):
        for delay in (1, 4):
            print(tap, delay, *(report[n, d, delay] for d in range(4)))
    name, sweep, data = tower(Row("", 1, left=bank.WEST), 434000)
    if any(data[key] != value for key, value in report.items()):
        raise AssertionError("different controls on the original orbit")
    print(name, "unprepared clock, ticks 434000 through 434063")
    print("Every four ticks", *(sum(b << i for i, b in enumerate(w)) for w in sweep))
