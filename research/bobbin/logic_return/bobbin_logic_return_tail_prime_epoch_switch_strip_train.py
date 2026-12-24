"""A migrating conditional flip register and a subsequent autonomous width choice."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_head as head
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

UNIT = "0001" * 3


def pins(enable, data):
    if enable not in (0, 1) or data not in (0, 1):
        raise ValueError("nonbinary input")
    return f"{1-enable}111100{1-data}0010"


def register(enable, data):
    return ("00101100101", "00101101011", "00001011101", "00001011111")[2*enable + data]


def launch(count, enable, data, payload):
    if count < 0:
        raise ValueError("negative count")
    return UNIT * (3 + count) + pins(enable, data) + binary(payload) + "1"


def send(v):
    """Eight ticks in an east-moving frame, starting with one carrier unit."""
    x = int((UNIT + v)[::-1], 2)
    for _ in range(8):
        x ^= (x >> 1) | (x >> 2)
    return format(x, f"0{len(UNIT)+len(v)}b")[::-1]


def replay(count, enable, data, payload, backend="auto"):
    """Check every intermediate instruction and both exteriors in ordinary rows."""
    start = v = launch(count, enable, data, payload)
    row = Row("00" + v, 1, left="10")
    t = pairs = steps = 0
    windows, expected = [], []

    def record():
        cells = "101" + "01" * pairs + "00" + v + "00"
        windows.append((t, -2, len(cells)))
        expected.append(cells)

    def execute(wanted):
        nonlocal v, pairs, t, steps
        d, p = head.instruction(v)
        if (d, p) != wanted:
            raise AssertionError((steps, wanted, d, p))
        v = head.rewrite(v)
        pairs += p
        t += d
        steps += 1
        record()

    record()
    body = v[12*(3+count):]
    for k in range(3 + count):
        execute((4, 4))
        execute((2, 0))
        execute((2, 0))
        body = send(body)
        if v != UNIT * (count + 2 - k) + body or t != 8 * (k + 1):
            raise AssertionError(("carrier", k))
        if k >= 2 and body[:11] != register(enable, data ^ (enable & (k-2))):
            raise AssertionError(("conditional flip", k))
    result = data ^ (enable & count)
    execute((3-enable, 1))
    execute((2, 0))
    execute((2+enable, enable))
    if v[:3] != "10" + str(result):
        raise AssertionError("arrival")
    execute((2, 0))
    if v[:3] != "00" + str(result) or t != 8*(3+count)+9:
        raise AssertionError("readback")
    release, width = t, len(v)
    windows.append((release + 1, release - 1, 1))
    expected.append(str(result))
    execute((2+result, 1))
    if len(v) != width + result:
        raise AssertionError("width")
    for _ in range(steps):
        v = head.restore(v)
    if v != start:
        raise AssertionError("inverse")
    engine, observed = sample(row, windows, backend)
    if len(expected) != len(observed):
        raise AssertionError("number of samples")
    for (tick, _, _), x, y in zip(windows, observed, expected):
        if x != y:
            raise AssertionError(("physical row", tick))
    return engine, result, release, t, pairs, width + result


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", nargs="?", type=int, default=63)
    parser.add_argument("--payload", default="1001011")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for e in range(2):
        for d in range(2):
            name, bit, release, t, pairs, width = replay(args.count, e, d, args.payload, args.backend)
            print(f"{name}  E={e}  D={d}  count={args.count}  result={bit}  "
                  f"release={release}  tick={t}  pairs={pairs}  width={width}")
