"""Two bits on the 39-tick, 18-cell moving clock."""

from research.moving_reel.march_duo.moving_reel_march_duo import EMIT, FIRST, KEEP, PAIR, prepend
from research.moving_reel.march_pack.moving_reel_march_pack import scan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# Earlier KEEP count, scan time, pad length, pad value, reference,
# later KEEP count and packed output table.
HOPS = (
    (0, 0, 0, 0x0, 0x4f98f7, 1, 0xb1),
    (1, 8, 8, 0xa0, 0xaaf98f7, 3, 0x36),
    (2, 8, 6, 0x7, 0x2d74f98f7, 4, 0xe1),
    (2, 9, 4, 0x8, 0x2d74f98f7, 3, 0xd8),
    (2, 9, 7, 0x21, 0x2d74f98f7, 3, 0x2d),
    (2, 9, 8, 0x38, 0x2d74f98f7, 3, 0x9c),
    (2, 9, 11, 0x2f8, 0x2d74f98f7, 3, 0x27),
)
BASE = "155155"
SHORT = (
    "44042005042104",
    "104141412211",
    "400322050024505",
    "52422121141",
    "155155155155",
    "320011010402130101",
    "155155114504400",
    "022231014122040",
    "15515522405054",
    "22401522022203",
    "1551551244040000003",
    "45465544055546",
    "15515523535000000002",
    "1212103201155155",
    "155155515551155",
    "1212103201114504400",
    "1551551144244506",
    "121210320122405054",
    "155155462425425",
    "12121032011244040000003",
)


def program(n):
    if n < 36:
        raise ValueError("supply at least 36 blocks")
    k, residue = divmod(n-36, 20)
    return BASE*k+SHORT[residue]


def setup(n, gate, a, b, east=""):
    """Compile one field for the required cone, common across the four pairs."""
    route = program(n)
    width = 57*n+195
    west = prepend([FIRST, EMIT[gate], KEEP, KEEP, KEEP], bytearray(width))
    for i in reversed(route):
        p, t, length, low, ref, q, _ = HOPS[int(i)]
        west = scan(t, length, low, ref, prepend([KEEP]*q, west))
        west = prepend([KEEP]*p, west)[:width]
    return Row("".join(map(str, reversed(west)))+f"{PAIR[2*a+b]:024b}"[::-1]+east,
               -width, "0", "0")


def expected(n, gate, a, b):
    t = x = 0
    state = 2*a+b
    result = [(0, 0, 24, PAIR[state])]
    for i in program(n):
        p, ticks, length, _, _, q, code = HOPS[int(i)]
        t += 26*(p+q)+ticks
        x += ticks-length-13*(p+q)
        state = code >> (2*state) & 3
        result.append((t, x, 24, PAIR[state]))
    assert (t, x, state) == (39*n, -18*n, 2*a+b)
    value = gate >> state & 1
    result.extend([(t+26, x-1, 1, a), (t+52, x-14, 1, b),
                   (t+130, x-65, 24, PAIR[2*b+value])])
    return result


def replay(n, gate, a, b, backend="auto", *, east=""):
    row = setup(n, gate, a, b, east)
    checks = expected(n, gate, a, b)
    name, got = sample(row, [v[:3] for v in checks], backend)
    assert [int(v[::-1], 2) for v in got] == [v[3] for v in checks]
    return name, got[-3], got[-2], int(got[-1][::-1], 2)
