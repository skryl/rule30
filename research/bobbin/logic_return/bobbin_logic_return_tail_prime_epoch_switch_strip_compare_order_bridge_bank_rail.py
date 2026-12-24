"""Two light-speed transmissions linked by an actual register write."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay as relay


bank = relay.bank


@dataclass(frozen=True)
class Flight:
    source: int
    target: int
    launch: int
    contact: int
    sent: int
    mask: int
    received: int
    old: int
    new: int


def path(i, j, v):
    """The source travels right one physical cell per tick."""
    if i+2 > j or (j-i) % 2:
        raise ValueError("expected increasing rays of the same parity")
    d = (j-i-2)//2
    u = v-d
    if u < 0:
        raise ValueError("start before the initial row")
    return [(u+r, i-u+r, 3) for r in range(d+1)] + [(v+1, j-v-1, 1)]


def read(i, j, v, data, flipped=False):
    """Read the whole path and check every physical XOR mask."""
    d = (j-i-2)//2
    if len(data) != d+2:
        raise ValueError("number of windows")
    sent = int(data[0][0]) ^ int(flipped)
    z = sent
    mask = 0
    for n in range(d):
        first, upper, lower = map(int, data[n])
        if n > 0 and first != z:
            raise AssertionError(("path", n))
        z ^= upper | lower
        mask ^= upper | lower
    received, guard, old = map(int, data[-2])
    if flipped and d == 0:
        received ^= 1
    new = int(data[-1])
    if received != z or guard != 0 or new != (old ^ received):
        raise AssertionError(("arrival", i, j))
    return Flight(i, j, v-d, v, sent, mask, received, old, new)


def one(case, *, flipped=False, backend="auto"):
    """Flip at launch only in a separate diagnostic comparison."""
    row, t, j, _, _ = case
    if j != 118:
        raise ValueError("the first path runs from ray 30 to ray 118")
    _, delay, index, _, _ = relay.shield.program(t)
    v = t+delay+index+8
    windows = path(30, j, v)
    flip = windows[0][:2] if flipped else None
    name, data = bank.sample(row, windows, backend, flip=flip)
    return name, read(30, j, v, data, flipped)


def linked(q, r, *, flipped=False, backend="auto"):
    """Compare counts and transmit through rays 30, 118 and 214124."""
    row, t, j, _, _ = relay.inputs(q, r, counts=True)
    _, delay, index, _, _ = relay.shield.program(t)
    first = t+delay+index+8
    k, later, _, _, _ = relay.program(first+1)
    a = path(30, j, first)
    b = path(j, k, later)
    flip = b[0][:2] if flipped else None
    name, data = bank.sample(row, [(t, 30-t, 89)]+a+b, backend, flip=flip)
    if data[0][0]+data[0][-1] != f"{q}{r}":
        raise AssertionError("input pair")
    x = read(30, j, first, data[1:1+len(a)])
    y = read(j, k, later, data[1+len(a):], flipped)
    if x.new != (y.sent ^ int(flipped)):
        raise AssertionError("stored value missing at relaunch")
    if (x.sent, x.mask, x.received, x.new) != (1-q, 1, q, 1-r):
        raise AssertionError("first transfer")
    if y.mask or y.new != (int(q <= r) ^ int(flipped)):
        raise AssertionError("expected the implication of the loaded bits")
    return name, x, y


if __name__ == "__main__":
    for q, r in relay.PAIRS:
        name, a, b = linked(q, r)
        print(f"{name} {q}{r}, first {a.launch} to {a.contact}: "
              f"{a.sent} XOR {a.mask}={a.received}, {a.old}->{a.new}, "
              f"second {b.launch} to {b.contact}: "
              f"{b.sent} XOR {b.mask}={b.received}, {b.old}->{b.new}", flush=True)
    print("Diagnostic flip at the second launch only", linked(1, 1, flipped=True)[2])
