"""Prepare a literal third rank and select either earlier operand."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail as rail


bank = rail.bank
BASE = 936
TIME = 105
INPUTS = tuple(product(range(2), repeat=3))


def next_word(west, here):
    """Fixed temporal answer on the next ray, by four doublings.

    A 16-bit word stores ticks in order from the low bit. The equation
    is X = a XOR (m AND rotate(X, 1)). Compose with itself four times.
    A high anywhere in 'here' kills the final dependence on X.
    """
    if not here:
        raise ValueError("cannot erase the next operand from a zero guard")

    def rotate(x, n):
        return ((x << n) & 65535) | (x >> (16-n))

    a = rotate(west ^ here, 1)
    m = rotate(here ^ 65535, 1)
    for k in (1, 2, 4, 8):
        a ^= m & rotate(a, k)
        m &= rotate(m, k)
    if m:
        raise AssertionError("transient did not clear")
    return a


@lru_cache(maxsize=1)
def board():
    """Temporal words, indexed by positive ray, through the next guard."""
    ref = list(bank.reference(118, BASE+15))[BASE:]
    words = [0] + [sum(((v >> i) & 1) << u for u, v in enumerate(ref))
                   for i in range(118)]
    while words[-1]:
        words.append(next_word(words[-2], words[-1]))
    if words[-2].bit_count() % 2 != 1:
        raise AssertionError("guard did not yield the next tap")
    return tuple(words)


@lru_cache(maxsize=4)
def phase(low):
    """Choose one of four prepared lower words before receiving the pin."""
    z = board()
    t = TIME+4*(len(z)-1)*16
    for i, a in enumerate(low):
        if ((z[bank.locate(i)] >> ((t-BASE) % 16)) & 1) != a:
            t += 4 << i
    return t


def cell(low, i, u):
    return (board()[i] >> ((phase(low)-BASE+u) % 16)) & 1


@lru_cache(maxsize=4)
def prepare(low):
    pairs = bank.deep.history(0)
    if len(pairs) != TIME:
        raise AssertionError("unexpected pin time")
    z = board()
    j = len(z)
    delta = 2*TIME-(j-1)
    length = 28*TIME-delta
    p = phase(low)
    k = (p-BASE) % 16
    bg = bank.periodic(p % 4)
    east = "".join("1" if (x >> k) & 1 else "0" for x in reversed(z[1:]))
    west = "".join(str((bg >> (i % 28)) & 1) for i in range(0, j-length-57, -1))
    start = bank.bridge.inverse(pairs, east+west)
    if start[length:] != bank.WEST*2:
        raise AssertionError("wrong periodic exterior")
    return start[:length][::-1], delta


def literal(a, b, e):
    tape, delta = prepare((a, b))
    gap = 58
    source = bank.deep.high.layout((1, 1, 1, 0, e))
    east = "".join(str(source[i-gap]) for i in range(1, gap+source.start+len(source.data)))
    row = bank.Row(tape+east, 1-28*TIME, left=bank.WEST)
    return row, gap+113-delta


def four(a, b, e):
    return 1-a, b ^ (1-a), e ^ (1-(a & b))


@dataclass(frozen=True)
class Plan:
    ray: int
    launch: int
    contact: int
    mask: int


def schedule(i, other):
    """The same times for all four assignments of sender and initial target."""
    j = len(board())
    ray = bank.locate(i)
    d = (j-ray-2)//2
    if j != ray+2*d+2:
        raise ValueError("wrong parity")
    x, y = ((a, other) if i == 0 else (other, a) for a in (0, 1))
    u = next(n for n in range(16) if cell(x, j-2, d+n) != cell(y, j-2, d+n))
    sign = cell(x, ray, u) ^ cell(x, j-2, d+u)
    return Plan(ray, TIME+u, TIME+u+d, sign)


def verify(a, b, e, *, flights=True, backend="auto"):
    row, pin = literal(a, b, e)
    j = len(board())
    low = (a, b)
    plans = (schedule(0, b), schedule(1, a)) if flights else ()
    early = [(0, pin, 1)]
    for t in range(TIME, TIME+33):
        early.extend(((t, 30-t, 89), (t, j-2-t, 3)))
    late = set()
    for plan in plans:
        for t in (plan.contact, plan.contact+16):
            late.update(((t, j-2-t, 3), (t+1, j-t-1, 1)))
    windows = early + sorted(late)
    name, data = bank.sample(row, windows, backend)
    frames = dict(zip(windows, data, strict=True))
    if int(data[0]) != e:
        raise AssertionError("incorrect high pin")
    old = e
    word = a, b, e
    states = []
    for u in range(33):
        t = TIME+u
        lower = frames[t, 30-t, 89]
        pulse, guard, high = map(int, frames[t, j-2-t, 3])
        triple = int(lower[0]), int(lower[-1]), high
        if triple != (cell(low, 30, u), cell(low, 118, u), old):
            raise AssertionError(("word", u, triple))
        if pulse != cell(low, j-2, u) or guard:
            raise AssertionError(("upper control", u))
        if u % 4 == 0:
            if triple != word:
                raise AssertionError(("four-tick law", u, triple))
            states.append(triple)
            word = four(*word)
        old ^= pulse
    results = []
    for plan in plans:
        at = plan.launch
        sent = int(frames[at, 30-at, 89][plan.ray-30])
        t = plan.contact
        pulse, guard, old = map(int, frames[t, j-2-t, 3])
        new = int(frames[t+1, j-t-1, 1])
        repeated = frames[t+16, j-2-t-16, 3]
        second = int(frames[t+17, j-t-17, 1])
        if guard or pulse != (sent ^ plan.mask) or new != (old ^ pulse):
            raise AssertionError(("transfer", plan))
        if repeated != f"{pulse}0{1-old}" or second != 1-new:
            raise AssertionError(("repeated transfer", plan))
        results.append((sent, old, new))
    return name, tuple(states), tuple(results)


if __name__ == "__main__":
    for i, other in product(range(2), repeat=2):
        print(f"Sender {i}, other bit {other}, {schedule(i, other)}")
    for bits in INPUTS:
        name, states, writes = verify(*bits)
        print(f"{name} {bits} → {states[1]} in four ticks, later contacts {writes}", flush=True)
