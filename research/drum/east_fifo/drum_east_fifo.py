"""Read two independent bits in order at successive full Carry registers."""

from argparse import ArgumentParser

from research.drum.east_connect.drum_east_connect import ROUTE
from research.drum.east_dual.drum_east_dual import INITIAL, KEEP, MIDDLE, STORED
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import TURN, instructions, next_pair, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SECOND = (
    319205, 327891, 191629, 339237, 335706, 336172, 459778, 287847, 454830,
    405929, 514177, 512557, 421719, 490555, 56165, 229754, 263300, 109996,
    309352, 446379, 55221, 86373, 343208, 191148, 179550, 167980, 232398,
    264867, 428121, 301238, 144877, 451501, 327847, 136807, 161841, 450393,
    273077, 470607, 366564, 218899, 291764, 380427, 445318, 459284, 87160,
    316919, 324005, 21035, 143806, 136255, 507591, 491308, 251804, 279298,
    437921, 353534, 133972, 312000, 232803, 421027, 185343, 429123, 55058,
    514505, 343821, 134091, 60093, 117613, 291582, 461426, 152943, 305677,
    494781, 444319, 427109, 343559, 338282, 174363, 466872, 106780, 363975,
    147226, 140331, 454215, 56174, 503080, 396214, 218368, 287856, 285274,
    359863, 108378, 110395, 337970, 357122, 75886, 128614, 202918, 257477,
    447925, 64996, 472400, 289378, 110878, 56858, 295493, 311111, 55680,
    20685, 9317, 291001, 481587, 418907, 135890, 87567, 352722, 238786,
    231265, 425659, 151558, 63640, 37170, 100188, 217324, 355637, 428505,
    226972, 110592, 406231, 313638, 140317, 197888, 315659, 147168, 323610,
)
PHASES = (*STORED, 0x383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449)
HANDOFFS = (*MIDDLE, 0x5192e598a68cd0498c0f19ff4b03b88781a7ca7f0a96143f8f4cca328e290d2bdb71f3310bea552225f2bc1489c8189583b1c222b21f0ecc1409f84cfe5d0ba9b65a112910444e51af09eea8c8ceec49)
PULSES = (0xa95bd8cc97cb32065ceb479a59e2aa1316814feb2960c, 0xe4a6e414be0fd7065ceb479a59e2aa1316814feb2960c)


def program(m, policy):
    if m < 0:
        raise ValueError("expected a nonnegative delay")
    return (TURN,)*(165+60*m) + ROUTE + SECOND + instructions(2, policy)


def install(a, b, m=0, policy=KEEP, left="0", right="0"):
    """Only sites 209 and 219 vary with the two data bits."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    west = strip(program(m, tuple(policy)))
    x = INITIAL ^ (a << 221) ^ ((1-b) << 231)
    return Row(west+f"{x:0650b}"[::-1], -12-len(west), left, right)


def replay(a, b, m=0, policy=KEEP, backend="auto", left="0", right="0"):
    """Check both reads, the merged eastern packet and one physical toggle."""
    policy = tuple(policy)
    row = install(a, b, m, policy, left, right)
    seq = program(m, policy)
    controls = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    clocks = [(13*k, -12-6*k, 640) for k in range(165, 166+60*m, 20)]
    head = (2730+780*m, -1272-360*m, 640)
    crossing = (4212+780*m, -1956-360*m, 180)
    source = (crossing[0], crossing[1]+124)
    slots = [(4485+780*m+1560*j, -2082-360*m-720*j, 20) for j in range(len(policy)+1)]
    windows = sorted(controls + clocks + [head, crossing] + slots)
    key = 2*a+1-b
    branches = []
    for f in (0, 1):
        name, data = sample(row, windows, backend, flip=source if f else None)
        raw = {u: int(s[::-1], 2) for u, s in zip(windows, data)}
        if tuple(raw[u] for u in controls) != seq:
            raise AssertionError(("unread command changed", f))
        if any(raw[u] != PHASES[key] for u in clocks):
            raise AssertionError(("eastern memory", f))
        if raw[head] != HANDOFFS[key] or raw[head] % (1 << 20) != seed(1, a):
            raise AssertionError(("first register", f))
        if (raw[head] >> 564) & 1 != b:
            raise AssertionError(("pending second value", f))
        if raw[crossing] != PULSES[b] or (raw[crossing] >> 124) & 1 != b:
            raise AssertionError(("wrong source", f))
        q, v = 1, b ^ f
        history = []
        for j, u in enumerate(slots):
            if raw[u] != seed(q, v):
                raise AssertionError(("Carry packet", f, j, raw[u], seed(q, v)))
            history.append((q, v))
            if j < len(policy):
                q, v = next_pair(*policy[j], q, v)
        branches.append(tuple(history))
    return name, (head[0], head[1]+11, a), source, (slots[0][0], slots[0][1]+11, b), tuple(branches)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--slots", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("a, b, backend, first pin, source, second pin, ordinary and source-flip histories")
    for i in (0, 1):
        for j in (0, 1):
            print(i, j, replay(i, j, args.delay, KEEP*args.slots, args.backend))
