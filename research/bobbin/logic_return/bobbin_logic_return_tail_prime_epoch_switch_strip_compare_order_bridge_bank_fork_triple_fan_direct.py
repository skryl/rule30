"""Follow a fresh XOR through three latch operations and a remote write."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan as fan


bank = fan.bank
rail = fan.rail


@dataclass(frozen=True)
class Trace:
    first: rail.Flight
    modes: tuple
    latch: tuple
    flight: rail.Flight


def inputs(a, b, z):
    """Physical R=A, S=NOT B, C=NOT Z."""
    if (a, b, z) not in fan.fork.TRIPLES:
        raise ValueError("expected three bits")
    return fan.row(a, 1-b, z)


def short(a, b, z, visit, *, backend="auto"):
    """Record the first flight and all three literal modes."""
    if visit < 183:
        raise ValueError("negative first departure")
    windows = rail.path(32, 400, visit)
    checks = [(u, 400-u, 6) for u in range(visit+1, visit+7)]
    name, raw = bank.sample(inputs(a, b, z), windows+checks, backend)
    first = rail.read(32, 400, visit, raw[:len(windows)])
    words = [tuple(map(int, text)) for text in raw[-len(checks):]]
    modes = tuple(y[0] for y in words[:3])
    latch = tuple(y[3] for y in words[1:5])
    if (first.sent, first.mask, first.old, first.new) != (a, 0, 1-b, modes[0]):
        raise AssertionError("first transmission")
    if modes != (a ^ (1-b), b, b) or latch[0] != a & (1-b):
        raise AssertionError("inputs to latch")
    for i, mode in enumerate(modes):
        if words[i+1][1:3] != (1, 1-mode) or latch[i+1] != mode & (1-latch[i]):
            raise AssertionError(("latch step", i))
    if latch[-1] != a & b or words[-1][-1] != 1-latch[-1]:
        raise AssertionError("physical launch")
    return name, first, modes, latch


def run(a, b, z, k=0, *, backend="auto"):
    """Two independent samplings from the same unmodified initial row."""
    if k < 0:
        raise ValueError("nonnegative repetition required")
    visit = 176765+16*k
    receive = visit+5+43731
    _, first, modes, latch = short(a, b, z, visit, backend=backend)
    windows = rail.path(403, fan.TARGET, receive)
    name, raw = bank.sample(inputs(a, b, z), windows, backend)
    flight = rail.read(403, fan.TARGET, receive, raw)
    extra = rail.read(405, fan.TARGET, receive, raw[1:])
    old = (1-z) ^ (k % 2)
    if (flight.sent, flight.mask, flight.old, flight.new) != (latch[-1], 1, old, (1-old) ^ (a & b)):
        raise AssertionError("remote update")
    if (extra.sent, extra.mask) != (1-latch[-1], 0):
        raise AssertionError("second launch")
    return name, Trace(first, modes, latch, flight)


if __name__ == "__main__":
    for pins in fan.fork.TRIPLES:
        engine, result = run(*pins)
        print(engine, pins, result, flush=True)
