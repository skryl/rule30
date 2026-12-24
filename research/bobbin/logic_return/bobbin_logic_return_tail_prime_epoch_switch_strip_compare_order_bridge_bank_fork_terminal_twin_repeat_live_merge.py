"""Two physical NORs, a distant overwrite, and a recurrent computed address."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live as live
from research.general.rule30.rule30 import Row


WEST = 53204
H = live.H
PINS = (WEST, WEST-1, H-2, H-3)
SLOTS = (8000, 360000, 32, 85536)


def initial(z, bits):
    a, b, c, d = bits
    row = live.initial(z, c, d)
    i = WEST-1-row.start
    if i < 0 or row.data[i:i+2] != "00":
        raise AssertionError("remote phase")
    return Row(row.data[:i]+str(b)+str(a)+row.data[i+2:], row.start)


def table(a, b, c, d):
    u, s = 1-(a | b), 1-(c | d)
    q = u & s
    return u, s, b ^ (a | s), q


def replay(z, bits, slots=SLOTS, backend="auto"):
    row = initial(z, bits)
    if tuple(row[i] for i in PINS) != bits:
        raise AssertionError(("literal inputs", bits))
    a, b, c, d = bits
    u, s, v, q = table(*bits)
    end = slots[0]+slots[1]
    contact = end+slots[2]
    # The first visit after the remote gate starts with a complement.
    branch = 1-q
    j = live.FAR if branch else live.NEAR
    windows = [(1, WEST-1, 1), (3, H-3, 1), (2541, H-2-2541, 3)]
    windows += [(t, H-t, 1) for t in (2542, 2544, 7056, slots[0], slots[0]+32)]
    windows += [(t, H-t, j-H+1) for t in (end-16, end)]
    windows += [(contact, j-contact, 1), (contact+32, H-contact-32, 1)]
    if branch:
        windows += [(contact+85533, j-2-contact-85533, 2), (contact+85534, j-contact-85534, 1)]
    else:
        windows.append((contact+14798, j-contact-14798, 1))
    name, cells = live.repeat.check(row, windows, backend)
    expected = [str(u), str(s), f"{b}{a}{s}", str(v), str(q), str(q), str(q), str(branch)]
    if cells[:8] != expected:
        raise AssertionError(("gate", bits, cells[:8], expected))
    first, second, old, nextq = cells[8:12]
    if first[:-1] != second[:-1] or first[-1] == second[-1] or int(second[0]) != branch:
        raise AssertionError(("address", bits, j))
    if old != second[-1] or int(nextq) != q:
        raise AssertionError(("hold", bits, j))
    if branch:
        pair = cells[-2]
        if pair[1] != "1" or pair[0] == cells[-1]:
            raise AssertionError(("overwrite", bits))
    elif cells[-1] == old:
        raise AssertionError(("complement", bits))
    return name, (u, s, v, q, j, int(old), int(cells[-1]))


if __name__ == "__main__":
    source = live.compiled(SLOTS, "auto")
    for data in product(range(2), repeat=4):
        print(data, replay(source, data), flush=True)
