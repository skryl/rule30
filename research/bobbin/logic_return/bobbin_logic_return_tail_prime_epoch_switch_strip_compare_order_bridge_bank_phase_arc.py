"""Find a rising control difference right before a second physical launch."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase as phase


rail = phase.rail
bank = rail.bank


def choose(sender, pulse, t, delay, period):
    """Compare phase zero with phase four on the fixed zero input."""
    def different(u):
        return sender(u) != sender(u+4)
    u = next(v for v in range(t, t+period)
             if different(v) and pulse(v+delay) != pulse(v+delay+4))
    b = max(v for v in range(u-4, u) if not different(v))
    return b, u


@dataclass(frozen=True)
class Delivery:
    pin: int
    first: rail.Flight
    wait: tuple
    second: rail.Flight


def schedule(backend="auto"):
    j, _ = phase.CANDIDATES[2]
    delay = (j-120)//2
    _, near = phase.prefix(0, 1, backend)
    _, far = phase.prefix(0, 2, backend)
    t = 20+(j-1)*16+47
    return choose(lambda v: near(v)[2], lambda v: far(v)[0], t, delay, 16)


def play(b, u, *, backend="auto"):
    """Replay both legs and every intervening tick of memory."""
    j, s = phase.CANDIDATES[2]
    d = (j-120)//2
    if not (u-4 <= b < u) or u < s:
        raise ValueError("need a recent contact in the periodic regime")
    # See phase.prefix for the full prefix checks. Through ray 118 the
    # return already holds at tick 160, well before the first departure.
    shift = 32*((u-s)//32)
    v, w = b-shift, u-shift
    first = rail.path(30, 118, v)
    second = rail.path(118, j, w+d)
    middle = [(t, 116-t, 3) for t in range(v+1, w)]
    records = []
    for q in (0, 1):
        engine, data = bank.sample(phase.row(q), first+middle+second, backend)
        a = rail.read(30, 118, v, data[:len(first)])
        h = rail.read(118, j, w+d, data[-len(second):])
        held = []
        x = a.new
        for item in data[len(first):-len(second)]:
            pulse, guard, old = map(int, item)
            if old != x or guard:
                raise AssertionError("hold")
            x ^= pulse
            held.append(pulse)
        if x != h.sent:
            raise AssertionError("relaunch lost the fresh value")
        records.append(Delivery(q, a, tuple(held), h))
    a, c = records
    if a.first.old != c.first.old or a.first.new == c.first.new or a.wait != c.wait:
        raise AssertionError("first branch")
    if a.second.sent == c.second.sent or a.second.received == c.second.received:
        raise AssertionError("second branch")
    if a.first.mask != c.first.mask or a.second.mask != c.second.mask:
        raise AssertionError("nonuniform flight mask")
    return engine, records


if __name__ == "__main__":
    b, u = schedule()
    print("First contact", b, "departure", u, "second contact", u+107002, flush=True)
    for offset in (0, 16):
        name, rows = play(b+offset, u+offset)
        for result in rows:
            print(name, result, flush=True)
