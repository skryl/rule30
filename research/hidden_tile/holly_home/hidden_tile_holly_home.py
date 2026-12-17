"""Return all eight register values to three stationary Rule 30 sites."""
from functools import lru_cache
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.hidden_tile.holly.hidden_tile_holly import ENTRY, SPIN, compile_table, packet, word
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

STOCK = 863665196630573900275863889223
PATCH = 0x737b121b147ce088 >> 35
FACE = 0x180699f5e9693a6f28739eef9fa28ee8b5f68085658de09efea9f5395036cc08c91d3aab468b19ed4157c24f1a443f6683835e067e
DEPTH = 5752
DIST = 407 + 9*DEPTH
DATE = 351 + 10*DEPTH
PERIOD = 69537
SEND = (SPIN,)*24+(271535,)
LAND = (223878,)+(SPIN,)*6
MARK = (3, 7, 1, 4, 5, 2, None, 6, 0)
RECV = (8, 4, 7, 1, 2, 3, 6, 5)
LABEL = tuple(MARK[(e+6)%9] for e in ENTRY)
ARRIVE = tuple(ENTRY.index(RECV[l]) for l in LABEL)


def stock(x):
    return STOCK >> (x % 101) & 1


def preload(target, ticks, pairs, backend):
    if not target:
        return ""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(ticks, target, pairs)
    border = "".join(map(str, pairs))
    result = run([INVERSE_EXE, backend], input=f"{ticks}\n{border}\n{target}\n",
                 text=True, check=True, capture_output=True)
    name, data = result.stdout.splitlines()
    if len(data) != len(target) or backend not in ("auto", name):
        raise AssertionError("invalid inverse scan")
    return data


def load(commands, target, backend):
    # The last two column values of the command boundary are independent
    # of all higher data. The preceding controls can be inverted in one pass.
    high = 0
    for q in commands:
        high = _evolve((high << 19) | q, 13)
    y = target+word(high, 19*len(commands))
    return preload(y, 13*len(commands), (0,), backend)


@lru_cache(maxsize=1)
def clock():
    z = FACE | (sum(stock(93+i)<<i for i in range(700)) << 426)
    z ^= 1<<426
    pairs = []
    for _ in range(314):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    return tuple(pairs)


@lru_cache(maxsize=10)
def turn(table, future="", backend="auto"):
    f = tuple(table[ARRIVE.index(i)] for i in range(8))
    commands = LAND + tuple(q for qs, _ in compile_table(f) for q in qs)
    target = load(commands, future, backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    assert len(y) == PERIOD+len(future)
    return y


def board(fs, i, backend="auto", right="0"):
    y = ""
    for table in reversed(fs):
        y = turn(tuple(table), y, backend)
    return Row(y+packet(i), -len(y), right=right)

def replay(fs, i=0, backend="auto", right="0"):
    """Read a complete orbit at each shift, each contact, and the fixed sites."""
    if i not in range(8):
        raise ValueError("expected a value in 0 through 7")
    fs = tuple(map(tuple, fs))
    row = board(fs, i, backend, right)
    windows = [(0, 0, len(packet(i)))]
    expected = [packet(i)]
    for j, table in enumerate(fs):
        tick = PERIOD*j
        m = LABEL[i]
        # At the last eastward arrival the mismatch is two rays farther
        # east and nine ticks later for each successive label.
        windows.append((tick+965+DATE+9*m, DEPTH-846+9*m, 2*m+2))
        contact = sum(stock(93+99*m+k) << k for k in range(2*m+2)) ^ (1 << (2*m))
        expected.append(word(contact, 2*m+2))
        windows.append((tick+965+DATE+314+91, DEPTH-1000, len(packet(ARRIVE[i]))))
        expected.append(packet(ARRIVE[i]))
        i = table[i]
        windows.append((tick+PERIOD, 0, len(packet(i))))
        expected.append(packet(i))
    _, actual = sample(row, windows, backend)
    if actual != expected:
        raise AssertionError(next((w, x, y) for w, x, y in
                                  zip(windows, actual, expected) if x != y))
    return tuple(int(s[4]+s[6]+s[7], 2) for s in actual[::3])


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int)
    parser.add_argument("table", nargs="+", help="eight output digits from 0 through 7")
    args = parser.parse_args()
    fs = tuple(tuple(map(int, x)) for x in args.table)
    for k, v in enumerate(replay(fs, args.value)):
        print(f"tick {k*PERIOD:6d}   sites 4, 6, 7   {v:03b}")


if __name__ == "__main__":
    main()
