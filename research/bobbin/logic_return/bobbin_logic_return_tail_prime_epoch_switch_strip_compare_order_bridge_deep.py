"""Read a high register through a self-timed local tag and load a new program."""

from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge as bridge
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_high as high
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1)
def end_pairs():
    # Generate the 105-pair pattern independently of the Lean packed table.
    # The actual five pins and the receiver code are absent from this cone.
    source = high.layout((0,)*5)
    data = tuple(source[i-57] for i in range(210))
    pairs = []
    while data:
        pairs.append(data[:2])
        data = tuple(a ^ (b | c) for a, b, c in zip(data, data[1:], data[2:]))
    return tuple(pairs)


def history(n):
    if n < 0:
        raise ValueError("expected nonnegative separation")
    distance = 58+448*n
    return tuple((bridge.wall(10*t-distance+1), bridge.wall(10*t-distance+2))
                 for t in range(280*n)) + end_pairs()


@lru_cache(maxsize=16)
def script(n, station, backend):
    return bridge.west(station, history(n), backend)


def layout(n, pins, station, backend="auto", tail=""):
    source = high.layout(pins)
    tape = script(n, station, backend)
    gap = 58+448*n
    east = "".join(str(source[j-gap]) for j in range(1, gap+114))
    return Row(tape+east+tail, 1-len(tape), left=bridge.order.WALL)


def read(trace):
    # Streaming observer. Only the first run of ten zeros is used.
    for i, bits in enumerate(trace):
        if bits[:10] == "0"*10:
            if bits[:26] != "00000000001001001100010111":
                raise AssertionError(("malformed first tag", i, bits))
            return i, int(bits[26])
    raise AssertionError("missing marker")


def replay(n, pins, station, backend="auto", tail=""):
    row = layout(n, pins, station, backend, tail)
    t = 105+280*n
    gap = 58+448*n
    answer = high.gate(*pins)
    expected = answer
    checks = []
    for m in range(4, t//5+1):
        high_digit = ((4*answer+m-4) % 8) >> 2
        checks.append(((5*m, gap+111-3*m, 1), str(high_digit)))
    for i, pair in enumerate(history(n)):
        checks.append(((i, i+1, 2), f"{pair[0]}{pair[1]}"))
    checks.append(((t, t+1, 2), f"{answer}1"))
    tick, pos = t, 2*t
    for cell in bridge.order.complete(station.cells):
        checks.append(((tick, pos+1-tick, 2), f"{expected}1"))
        for op in cell.digits():
            checks.append(((tick, pos-1-tick, 2), f"{int(op):02b}"))
            tick += 1
        pos += 2
        expected = cell.reference(expected)
    tick += 61
    pos += 16
    site = pos-tick
    s = station.bit
    checks.extend([((tick, site+1, 2), f"{expected}1"),
                   ((tick, site+14, 4), f"0{1-expected}{s}1"),
                   ((tick+2, site+16, 1), str(expected ^ s)),
                   ((tick+5, site+13, 1), str(expected ^ s))])
    checks.extend(((i, i+1, 27), None) for i in range(t+1))
    checks.sort()
    name, observed = sample(row, [w for w, _ in checks], backend)
    trace = []
    for (window, want), actual in zip(checks, observed, strict=True):
        if want is None:
            trace.append(actual)
        elif actual != want:
            raise AssertionError((window, want, actual))
    point, value = read(trace)
    if (point, value) != (t-17, answer):
        raise AssertionError(("marker", point, value, t-17, answer))
    return name, point, value, tick, site+1, expected, expected ^ s


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for n in (0, 3):
        for bit in (0, 1):
            station = bridge.Station((bridge.order.write(2, 1, 1),), 1)
            result = replay(n, (1, 1, 1, 0, bit), station, args.backend)
            name, first, answer, tick, site, written, updated = result
            print(f"{name} stored {bit} at {448*n+171}, first marker {first}, "
                  f"tag {answer} received at tick {first+17}, register {written} at tick "
                  f"{tick}, site {site}, updated latch {updated}")
