"""Check two initial pins, late raw logic and the following boundary move."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip as strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def initial(k, b, q, payload):
    if k < 0 or q not in (0, 1):
        raise ValueError("invalid wait or operand")
    return strip.launch(2 * k + 2, b, str(q) + "10001000000101000000000" + binary(payload))


def expected(b, q):
    return f"0{q & (1 - b)}1{q}{(1 - q) | b}{1 - (q & b)}{int(q == b)}"


def replay(k, b, q, payload, backend="auto"):
    word = initial(k, b, q, payload)
    n = 6 * k + 7
    date = 2 * n + 13
    delay = 4 if not q else 8 if b else 7
    recall = date + (11 if not q else 8 if b else 7)
    horizon = recall + (6 if b else 2)
    row = Row(word, 1, left="10")
    windows = [(t, -2, len(word) + t + 5) for t in range(horizon + 1)]
    engine, samples = sample(row, windows, backend)
    pairs = 0
    for t, cells in enumerate(samples):
        if cells != "101" + "01" * pairs + word + "00":
            raise AssertionError((t, pairs, word))
        if t == date:
            observed = cells[date + 2:date + 9]
            if observed != expected(b, q):
                raise AssertionError((observed, expected(b, q)))
            origin = pairs
        if date <= t <= date + delay and (pairs > origin) != (t == date + delay):
            raise AssertionError("incorrect next move")
        if t == recall:
            restored = pairs
            if pairs != n + 7 + int(observed[5]) or word[:4] != "000" + str(b):
                raise AssertionError("wrong position or recalled pin")
        if t >= recall and (pairs > restored) != (t == horizon):
            raise AssertionError("wrong move after recall")
        if t < horizon:
            jump, word = strip.tick(word)
            pairs += jump
    for _ in range(horizon):
        word = strip.back(word)
    if word != row.data:
        raise AssertionError("reverse walk failed")
    return engine, date, observed, delay


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=16)
    parser.add_argument("--payload", default="10100")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b, q in product((0, 1), repeat=2):
        name, t, out, delay = replay(args.k, b, q, args.payload, args.backend)
        print(f"{name}  tick={t}  b={b}  q={q}  raw={out}  wait={delay}")
