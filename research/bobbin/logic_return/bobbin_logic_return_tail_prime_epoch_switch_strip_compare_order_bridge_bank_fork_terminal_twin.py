"""Two independent NORs, a remote rewrite and the resulting physical branches."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal as terminal
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_early as early
from research.general.orbits.orbits import sample


PINS = (53204, 53203, 58285, 58284)
MEMORY = 58287
SHORT = 87867
LONG = 229338


def initial(bits, backend="auto"):
    base = early.preparation(backend)[:MEMORY+1]
    if tuple(int(base[k]) for k in PINS) != (0, 0, 1, 1):
        raise AssertionError("input phase")
    a, b, c, d = bits
    return terminal.place(base, PINS, (a, b, 1-c, 1-d))


def table(a, b, c, d):
    u, s = 1-(a | b), 1-(c | d)
    q = u & s
    return u, s, b ^ (a | s), q, LONG if q else SHORT


def replay(bits, backend="auto"):
    a, b, c, d = bits
    u, s, answer, q, j = table(*bits)
    row = initial(bits, backend)
    if tuple(row[k] for k in PINS) != bits:
        raise AssertionError(("literal inputs", bits))
    # Earlier aligned phase. Confirm the return before using it.
    tick = 7056+((2*(j-MEMORY)+527)//16)*16
    windows = [(1, 53204-1, 1), (3, MEMORY-3, 1)]
    windows += [(t, MEMORY-t-2, 3) for t in range(2541, 2545)]
    windows += [(7056, -7056, MEMORY+1), (tick, -tick, j+1)]
    windows += [(tick+dt, SHORT-2-tick-dt, 3) for dt in (0, 1, 5)]
    if q:
        windows.append((tick+6, LONG-2-tick-6, 3))
    windows.extend((t, -t, j+1) for t in (tick+16, tick+32))
    name, data = sample(row, windows, backend)
    if data[:2] != [str(u), str(s)] or data[2] != f"{b}{a}{s}":
        raise AssertionError(("first contacts", bits, data[:3]))
    if int(data[3][-1]) != answer or int(data[5][-1]) != q:
        raise AssertionError(("write", bits, data[2:6]))
    if data[6] != early.preparation(backend)[:MEMORY]+str(q):
        raise AssertionError(("restored prefix", bits))
    x, y, z = data[7], data[-2], data[-1]
    if x[:-1] != y[:-1] or x[-1] == y[-1] or x != z:
        raise AssertionError(("first flip", bits, j))
    expected = [f"{q}{q}", f"1{q}", f"{1-q}0"] + (["10"] if q else [])
    if [cells[:2] for cells in data[8:-2]] != expected:
        raise AssertionError(("recurring controls", bits))
    return name, (u, s, answer, q, j)


if __name__ == "__main__":
    for pins in product(range(2), repeat=4):
        print(pins, replay(pins), flush=True)
