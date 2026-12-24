"""Read a generated Rule 30 register with two adjacent moving cells."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_launch as launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def source(s, timer=False):
    if s not in (0, 1):
        raise ValueError("expected a binary pin")
    if not timer:
        return Row(f"{400+s:09b}", -10)
    # Independently run the whole timer through the 35-tick launch.
    seed = launch.layout(0, s, 0, 0)
    bits = list(seed.cone(-10, 54, 35))[-1]
    return Row("".join(map(str, bits)), -10)


def word(row, n):
    """Pack positions in increasing order. The new west edge moves by two."""
    if n < 0:
        raise ValueError("negative age")
    value = int(row.data, 2)
    for _ in range(n):
        value ^= (value << 1) | (value << 2)
    return Row(f"{value:b}", row.start-2*n)


def depth(row):
    width = -2-row.start
    western = int(row.data[:width], 2)
    change = western ^ 200
    return (change & -change).bit_length()-1 if change else None


def replay(s, n, timer=False, backend="auto", quiet_ticks=64):
    row = source(s, timer)
    state = word(row, n)
    j = depth(state)
    if (j is None) != (n == 0) or (j is not None and j > 7+2*n):
        raise AssertionError(("depth", n, j))
    last = quiet_ticks if j is None else j//2
    windows = [(n, -11-n, 67+2*n)]
    windows += [(n+t, n-4-t, 4) for t in range(last+2)]
    engine, (data, *trace) = sample(row, windows, backend)
    if data != "0"+state.data.ljust(65+2*n, "0")+"0":
        raise AssertionError(("generated word", s, n))
    for t, (signals, following) in enumerate(zip(trace, trace[1:])):
        b, d, r, h = map(int, signals)
        if following[2:] != f"{b ^ (d | r)}{d ^ (r | h)}":
            raise AssertionError(("gate", n, t, signals, following))
        changed = (d, b) != (0, t % 2)
        if changed != (j is not None and t == last):
            raise AssertionError(("arrival", s, n, j, t, signals))
    if j is not None and int(trace[last][1]) != 1-j % 2:
        raise AssertionError(("selector", j, trace[last]))
    return engine, j, trace[last], trace[last+1][2:]


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-power", type=int, default=12)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--timer", action="store_true")
    args = parser.parse_args()
    for k in range(args.max_power+1):
        for pin in range(2):
            engine, j, inputs, outputs = replay(pin, 2**k, args.timer, args.backend)
            print(f"{engine}  S={pin}  age=2^{k}  depth={j}  tick={j//2}  BDRH={inputs}  write={outputs}")
