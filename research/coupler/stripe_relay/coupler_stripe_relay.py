"""Simultaneous two-bit receivers on an ordinary Rule 30 orbit."""

from research.coupler.stripe_duplex.coupler_stripe_duplex import compare, install
from research.general.orbits.orbits import sample


def bits(digit):
    n = int(digit)
    return n & 1, n >> 1


def replay(program, enclosed=True, backend="auto", dense=True):
    """Check every receiver that has an empty slot before its next command."""
    x = install(program, enclosed)
    windows = []
    next_live = None
    targets = {}
    for i in reversed(range(len(program))):
        if next_live is not None and next_live >= i+2:
            j = next_live
            targets[i] = j
            t = 6*(j-i)
            dates = range(6, t+4) if dense else (6, t-4, t-3, t, t+1, t+2, t+3)
            windows += [(s, 29+12*i+s, 14) for s in dates]
        if program[i] != "0":
            next_live = i
    if not targets:
        raise ValueError("no address with a following gap and command")
    windows.sort()
    engine, values = sample(x, windows, backend)
    cells = {((j-29-s)//12, s): tuple(map(int, raw))
             for (s, j, _), raw in zip(windows, values)}
    outputs = {}
    for i, j in targets.items():
        a, b = bits(program[i])
        c, d = bits(program[j])
        t = 6*(j-i)
        if dense:
            for u in range(6, t):
                if cells[i, u][5]:
                    raise AssertionError(("early report", i, u))
                expected = a if u % 2 else a ^ b
                if cells[i, u][:2] != (expected, b):
                    raise AssertionError(("lost storage", i, u))
        first = cells[i, t-4][:13]
        second = cells[i, t-3][1:14]
        if first != (a ^ b, b)+(0,)*10+(c,):
            raise AssertionError(("first cone", i, first))
        if second != (b,)+(0,)*8+(c, 1, 1-c, c & (1-d)):
            raise AssertionError(("second cone", i, second))
        if cells[i, t][:8] != (a ^ b, b, 0, 0, c, 1, 1-c, c & d):
            raise AssertionError(("arrival", i, t))
        raw = 1 if cells[i, t+1][5] else 2 if cells[i, t+3][5] else 3
        if raw != int(program[j]) or cells[i, t+1][:3] != (a, b, c):
            raise AssertionError(("decode", i, raw))
        if cells[i, t+2][:4] != (a ^ (b | c), 1-b, 1-c, c & d):
            raise AssertionError(("first write", i))
        if cells[i, t+3][:2] != (a ^ (1-b ^ c), b ^ (c & (1-d))):
            raise AssertionError(("second write", i))
        y, z = cells[i, t+2][0], cells[i, t+3][1]
        if j > i+2:
            r, s = outputs[i+1][1:]
            if r != first[-1] or s != second[-1]:
                raise AssertionError(("wrong source", i))
            if y != (a ^ b ^ ((1-b) & r)) or z != (b ^ (r & s)):
                raise AssertionError(("broken link", i))
        outputs[i] = t, y, z
    return engine, outputs


def compare_at(a, b, first, second, backend="auto", dense=True):
    if first not in (0, 1) or second not in (0, 1):
        raise ValueError("binary storage required")
    text = str(first+2*second)+"0"+compare(a, b)
    engine, results = replay(text, True, backend, dense)
    t, y, z = results[0]
    if (t, y, z) != (12+6*min(a, b), first ^ (second | (a <= b)), second ^ (a < b)):
        raise AssertionError("wrong comparison")
    return engine, t, y, z, len(results)


def barrier(pair, gap, backend="auto"):
    """Read one farther station on the leading ray in two ordinary fields."""
    if pair not in range(4) or gap < 1:
        raise ValueError("expected a two-bit pair and a positive gap")
    t = 6*(gap+1)
    values = []
    for command in "12":
        x = install(f"0{pair}"+"0"*gap+command, False)
        windows = [(t+2, 41+t+2, 1), (t+8, 29+t+8, 1)]
        _, ticks = sample(x, windows, backend)
        values.append(tuple(map(int, ticks)))
    local = values[0][0] != values[1][0]
    remote = values[0][1] != values[1][1]
    if (local, remote) != (pair < 2, pair == 0):
        raise AssertionError(("unexpected transmission", pair, gap))
    return local, remote


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, nargs="?", default=73)
    parser.add_argument("b", type=int, nargs="?", default=51)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--sparse", action="store_true")
    args = parser.parse_args()
    for r in range(4):
        left, right = bits(r)
        name, time, y, z, count = compare_at(args.a, args.b, left, right,
                                              args.backend, not args.sparse)
        print(f"{name}  stations={count}  tick={time}  load={left}{right}  writes={y}{z}")
