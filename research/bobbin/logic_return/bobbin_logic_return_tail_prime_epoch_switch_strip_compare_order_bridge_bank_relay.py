"""Advance the two physical register bits into a third common gate."""

from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_shield as shield


bank = shield.bank
PAIRS = tuple(product(range(2), repeat=2))
BASE = 936


@lru_cache(maxsize=1)
def find_gate():
    """Follow temporal words of period 16 eastward from the second tap.

    A high on ray j erases any discrepancy at j+1 in one tick. The
    periodic answer there is therefore independent of the starting word
    after 16 iterations, unless ray j stays low. Stop at that guard.
    """
    k = bank.locate(1)
    ref = list(bank.reference(k, BASE+16))
    west = 0
    here = sum(((ref[BASE+i] >> (k-1)) & 1) << i for i in range(16))
    tick = 0
    while here:
        # Follow a frontier of known cells. Wait for the first actual
        # high at or after tick. Start phases are at most 15 ticks later.
        phase = tick % 16
        pulses = (here >> phase) | (here << (16-phase))
        tick += (pulses & -pulses).bit_length()
        east = 0
        for _ in range(16):
            x = west ^ (here | east)
            east = ((x << 1) & 65535) | (x >> 15)
        west, here = here, east
        k += 1
    return k+1, west, tick+16


@lru_cache(maxsize=16)
def program(t):
    """A single phase table for all four possible current input pairs."""
    gate, word, safe = find_gate()
    signals = {}
    for q, r in PAIRS:
        j, phase, ref = bank.schedule(t, (q,), 128)
        start = phase+8*((ref >> (j-1)) ^ r)-BASE
        signals[q, r] = tuple(word >> ((start+i) % 16) & 1 for i in range(16))

    def table(i):
        return tuple(signals[bits][i % 16] for bits in PAIRS)

    i = max(i for i in range(16) if table(i)[0] != table(i)[1])
    if table(i)[:2] == table(i)[2:]:
        i += 4
    f = table(i)
    if f[:2] == f[2:] or f[::2] == f[1::2]:
        raise AssertionError("both operands must affect the physical control")
    # The replay can observe an earlier copy of the phase after the
    # tighter high-by-high bound, rounded up to a multiple of 16.
    u = t+safe+(-safe % 16)
    return gate, u, i, f, signals


def replay(case, q, r, *, chain=True, backend="auto"):
    row, t, j, _, _ = case
    if j != 118:
        raise ValueError("expected a two-tap input")
    windows = [(t, 30-t, 89)]
    load = t
    if chain:
        _, delay, index, sign, _ = shield.program(t)
        s = t + delay + index + 8
        load = s+1
        windows += [(s, 116-s, 3), (load, 30-load, 89)]
    k, u, i, f, signals = program(load)
    windows += [(v, k-2-v, 3) for v in range(u, u+65)]
    name, data = bank.sample(row, windows, backend)
    if data[0][0]+data[0][-1] != f"{q}{r}":
        raise AssertionError("wrong incoming pair")
    a, b = q, r
    if chain:
        a, b = int(data[2][0]), int(data[2][-1])
        pulse, guard, old = map(int, data[1])
        if guard or pulse != (q ^ sign) or b != (old ^ pulse):
            raise AssertionError("wrong first write")
    frames = [tuple(map(int, frame)) for frame in data[-65:]]
    for v, (pulse, guard, old) in enumerate(frames[:-1]):
        if pulse != signals[a, b][v % 16] or guard:
            raise AssertionError(("bad second control", u+v, a, b))
        if frames[v+1][-1] != (old ^ pulse):
            raise AssertionError(("bad second write", u+v))
        if v >= 16 and old == frames[v-16][-1]:
            raise AssertionError(("missing complement", u+v))
    return name, load, (a, b), u+i, f[2*a+b], frames[i][-1], frames[i+1][-1]


def inputs(q, r, counts=False):
    if counts:
        return bank.comparison(2-r, 1+r, (q,))
    return bank.direct(r, (q,))


if __name__ == "__main__":
    print("Reference guard search", find_gate())
    for counts, chain in ((False, False), (True, True)):
        for q, r in PAIRS:
            data = replay(inputs(q, r, counts), q, r, chain=chain)
            name, t, bits, u, decision, old, new = data
            print(f"{name} initial {q}{r}, at {t} {bits}, at {u} "
                  f"ray 214124 control {decision}, write {old}->{new}")
