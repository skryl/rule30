"""A recurring timer launches a westward computation into two remote operands."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_timer as timer
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# Outward from site -2, including 107 fixed bits before the periodic part.
STOCK = f"{0x48F25E1AC6C3C95B6A38E855E06:0107b}"[::-1]
WIND = f"{0x4AB0EF:024b}"[::-1]


def layout(n, s, d, b):
    if n < 0 or any(bit not in (0, 1) for bit in (s, d, b)):
        raise ValueError("need a nonnegative spacing and binary pins")
    start = -183-24*n
    western = (STOCK + WIND*(4+n))[:-1-start]
    prefix = f"{1-b}{1-d}" + western[:-2][::-1]
    left = (WIND*2)[3:27]
    return Row(prefix + timer.Timer(s, 1, 0, 0).word(), start, left=left)


def replay(n, s, d, b, backend="auto"):
    row = layout(n, s, d, b)
    tick, site = 107+12*n, -74-12*n
    windows = [(4, 4, 1), (16, 15, 4)]
    windows.extend((t, 31-t, 3) for t in range(17, tick+1))
    windows.append((tick+1, site-1, 1))
    engine, observed = sample(row, windows, backend)
    answer, gate, *path, result = observed
    if (answer, gate, path[0][-1]) != (str(1-s), f"0{s}01", str(s)):
        raise AssertionError(("comparison gate", answer, gate, path[0]))
    for t, (old, new) in enumerate(zip(path, path[1:]), 17):
        target, selector, source = map(int, old)
        if selector or (target ^ source) != int(new[2]):
            raise AssertionError(("broken link", t, old, new))
        if t >= 35 and target != (t-35) % 2:
            raise AssertionError(("western data", t, target))
    if path[-1] != f"{b}{d}{s}" or int(result) != b ^ (d | s):
        raise AssertionError(("terminal operation", path[-1], result))
    visits = list(range(0, tick+1, 256))
    _, packets = sample(row, [(t, t-1, 21) for t in visits], backend)
    state = timer.Timer(s, 1, 0, 0)
    for t, packet in zip(visits, packets, strict=True):
        if packet != state.word():
            raise AssertionError(("timer return", t))
        state = state.advance()
    return engine, tick+1, site-1, len(visits)-1, int(result)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spacing", nargs="?", type=int, default=128)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for j in range(8):
        program, selector, target = map(int, f"{j:03b}")
        ans = replay(args.spacing, program, selector, target, args.backend)
        name, time, at, returns, bit = ans
        print(f"{name}  SDB={j:03b}  tick={time}  site={at}  reloads={returns}  result={bit}")
