"""A stationary comparison of two independent unbounded unary positions."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def layout(a, b, s, d, payload):
    if min(a, b) < 0 or s not in (0, 1) or d not in (0, 1):
        raise ValueError("nonnegative positions and binary pins required")
    data = (train.register(1, s) + "1" + train.UNIT * (4*a + 2*b) +
            train.register(1, d) + binary(payload))
    return Row(data, -9 - 48*a, left="1000")


def triples(row, backend="auto"):
    """Sample only site 4. Double the batch size without a timeout."""
    lo, hi = 0, 8
    while True:
        windows = [(8*k + phase, 4, 1) for k in range(lo, hi) for phase in (2, 3, 4)]
        _, trace = sample(row, windows, backend)
        for i in range(0, len(trace), 3):
            yield "".join(trace[i:i+3])
        lo, hi = hi, 2*hi


def latch(stream):
    """Return the timestamp, code and raw answer at the first valid triple."""
    for k, bits in enumerate(stream):
        if bits[:2] != "01":
            return 8*k + 4, bits[:2], int(bits[2])
    return None


def replay(a, b, s, d, payload, backend="auto"):
    row = layout(a, b, s, d, payload)
    tick, code, answer = latch(triples(row, backend))
    expected = (48*min(a, b) + 4, f"{int(b <= a)}{int(b < a)}", int(a < b if s else a == b))
    if (tick, code, answer) != expected:
        raise AssertionError(("first event", tick, code, answer, expected))
    t = tick - 4
    body = train.register(1, d) + payload
    windows, expected_rows = [], []
    for m in range(t//48 + 1):
        if m:
            for _ in range(6):
                body = train.send(body)
        residue = layout(a-m, b-m, s, d, body[11:])
        expected_rows.append(residue.data[9:] + "000")
        windows.append((48*m, residue.start + 9, len(expected_rows[-1])))
    if body[:11] != train.register(1, d) or len(body) != 11 + len(payload) + 12*(t//8):
        raise AssertionError("receiver or width")
    start = 3 + 24*b - t//2
    store = train.send(body)[11:]
    windows.extend([(t, start, len(body)), (t+8, start-4+11, len(store)),
                    (t+8, 8, 4), (t+9, 9, 2)])
    engine, actual = sample(row, windows, backend)
    if a < b:
        block, follow = f"{s}110", f"{1-s}0"
    elif a == b:
        block, follow = f"{1-s}0{d}0", f"{s ^ (1-d)}{d}"
    else:
        block, follow = f"{1-d}1{d}0", f"{d}{1-d}"
    expected_rows.extend((body, store, block, follow))
    for window, bits, wanted in zip(windows, actual, expected_rows, strict=True):
        if bits != wanted:
            raise AssertionError(("physical row", window))
    return engine, tick, code, answer, int(actual[-1][1]), len(store)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, default=63)
    parser.add_argument("b", nargs="?", type=int, default=63)
    parser.add_argument("--payload", default="1001011")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for select in range(2):
        for data in range(2):
            result = replay(args.a, args.b, select, data, args.payload, args.backend)
            name, tick, code, bit, out, size = result
            print(f"{name}  a={args.a}  b={args.b}  S={select}  D={data}  "
                  f"tick={tick}  code={code}  answer={bit}  write={out}  store={size}")
