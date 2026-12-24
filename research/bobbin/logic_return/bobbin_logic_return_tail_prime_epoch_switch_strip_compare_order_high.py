"""Follow a third generated bit and a five-input load in an interior Rule 30 counter."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch as latch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


FIELD = f"{0xa2967e92a138579de32d7354af6:0108b}"[::-1]


def gate(a, b, c, d, e):
    if b != c:
        return 1-a
    if b:
        return (1-a) | d | e
    return a | (1-d)


def layout(pins):
    if len(pins) != 5 or set(pins) - {0, 1}:
        raise ValueError("expected five bits")
    controlled = "".join(str(int(b)) for b in pins)
    return Row(latch.order.LEAD[::-1]+FIELD+controlled, -13, left=latch.order.WALL)


def digit(bits):
    return int(bits[0])+2*int(bits[15])+4*int(bits[110])


def check(words, expected):
    for m, bits in enumerate(words):
        if digit(bits) != (expected+m) % 8:
            raise AssertionError(("binary cycle", m, expected, digit(bits)))


def direct(pins, cycles=24, backend="auto"):
    if cycles < 1:
        raise ValueError("expected a positive cycle count")
    row = layout(pins)
    windows = [(5*m, 1-3*m, 113) for m in range(cycles+5)]
    engine, trace = sample(row, windows, backend)
    check(trace[4:], 4*gate(*pins))
    if tuple(pins[:4]) == (1, 1, 1, 0):
        if (int(trace[1][110]), int(trace[4][110])) != (1-pins[4], pins[4]):
            raise AssertionError(("inward read", pins))
    return engine, tuple(digit(bits) for bits in trace)


def generated(cells, q, s, cycles=160, backend="auto"):
    if cycles < 120:
        raise ValueError("expected at least 120 cycles")
    engine, n, r, pairs, trace = latch.record(cells, q, s, cycles, 114, backend)
    offset = latch.wake.WEST+1
    words = [bits[offset:] for bits in trace[::5]]
    first = 108+pairs[:4].index((0, 0))
    if words[first][:108] != FIELD:
        raise AssertionError(("field", first))
    params = tuple(map(int, words[first][108:113]))
    check(words[first+4:], 4*gate(*params))
    return engine, n, r, first, params, tuple(digit(w) for w in words)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in ((2, 1), (1, 2)):
        for s in (0, 1):
            cells = latch.tests(a, b, 2, 1)
            name, n, r, first, params, values = generated(cells, 0, s, backend=args.backend)
            print(f"{name}  A={a} B={b} S={s}  field={first}  load={params}  "
                  f"tick={n+5*116}  ray={r+2*116+111}  phase={values[116:125]}")
