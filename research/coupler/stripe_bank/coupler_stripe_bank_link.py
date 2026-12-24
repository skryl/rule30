"""A literal program and a clock register on a single unedited Rule 30 row."""
from itertools import product

from research.bobbin.logic_return import (
    bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay as relay,
)
from research.coupler.stripe_bank import coupler_stripe_bank_pin as pin
from research.coupler.stripe_dock import coupler_stripe_dock as dock
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

shield = relay.shield
bank = shield.bank


def eastern(a, b, d):
    """Apply the fixed fifteen-step cone at each eastern site, including ties."""
    stride = 1 << d
    original = dock.install(a+1, b+1, stride=stride)
    width = 12*(stride*(max(a, b)+1)+3)
    v = int(cone(original, 10, 10+width+30)[::-1], 2)
    for _ in range(15):
        v ^= (v >> 1) | (v >> 2)
    return f"{v & ((1 << width)-1):0{width}b}"[::-1]


def idle(word, ticks):
    """Two leftmost rays of the idle word. Neither input packet is present."""
    v = int((word+"1")[::-1], 2)
    for _ in range(ticks):
        yield v & 1, (v >> 1) & 1
        v ^= (v >> 1) | (v >> 2)


def arrange(program, a, b, low=(), exponent=None, max_cells=2_000_000):
    """The final copy gate supplies a high neighbour for the clock."""
    if not program or min(a, b) < 0 or any(v not in (0, 1) for v in low):
        raise ValueError("expected a nonempty program, unsigned counts and binary lower word")
    if len(low) > 1:
        raise ValueError("replay locates only the first two clock taps")
    code = tuple(program)+("01",)
    word = pin.layout(code, max_cells)
    d = len(word) if exponent is None else exponent
    if d != len(word) and not (d == 13 and code == ("01", "11", "01")):
        raise ValueError("unverified stride")
    if d >= max_cells.bit_length() or 12*((max(a, b)+1)*(1 << d)+3) > max_cells:
        raise OverflowError("count placement exceeds replay budget")
    u = (6 << d)*(min(a, b)+1)
    wait = (len(word)-2)//2
    t = u+wait
    if 28*t > max_cells:
        raise OverflowError("western preparation exceeds replay budget")
    source = Row(word+eastern(a, b, d), 10-len(word))
    gap = 2*wait-7
    pairs = tuple(idle(word, t))
    row, j, phase, delta = bank.attach(source, gap, pairs, tuple(low), 128)
    case = row, t, j, phase, (t, j-t)
    return case, u, delta-gap, d


def replay(program, a, b, low=(), exponent=None, backend="auto"):
    """Use only the initial row. Derive expected answers after installation."""
    case, u, origin, d = arrange(program, a, b, low, exponent)
    row, t, j, _, _ = case
    code = tuple(program)+("01",)
    word = pin.layout(code)
    windows = [(s, s+11-origin, 1) for s in range(u)]
    name, signal = sample(row, windows, backend)
    if signal != ["0"]*(u-1)+["1"]:
        raise AssertionError("incorrect first high")
    windows = [(s, s+10-len(word)-origin, len(word)) for s in range(0, u, 6 << d)]
    _, frames = sample(row, windows, backend)
    if frames != [word]*len(windows):
        raise AssertionError("early change at an idle boundary")
    # Changing the coordinate origin of a read leaves all bits unchanged.
    view = Row(row.data, row.start+origin, row.left, row.right)
    _, trail = pin.read_seed(view, u, code, int(a <= b), backend)
    end, site, out = trail[-1]
    if (end, site-origin, out[-1]) != (t, j-t, "1"):
        raise AssertionError("instruction and clock do not meet")
    result = int(out[-2])
    bank.verify(case, result, low, backend=backend)
    return name, case, result, [(s, i-origin, data[-2:]) for s, i, data in trail]


def chain(backend="auto"):
    """Swap the counts and vary one independent lower bit."""
    for q, a in product(range(2), repeat=2):
        b = 1-a
        name, case, value, trail = replay(("11",), a, b, (q,), backend=backend)
        _, load, pair, date, control, old, new = relay.replay(case, q, value, backend=backend)
        yield name, (q, a, b), trail, load, pair, date, control, old, new


if __name__ == "__main__":
    for record in chain():
        print(record)
