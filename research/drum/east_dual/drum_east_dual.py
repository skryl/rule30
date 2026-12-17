"""Two eastern input bits feed two successive complete Carry registers."""

from argparse import ArgumentParser

from research.drum.east_connect.drum_east_connect import ROUTE
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import TURN, instructions, next_pair, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SECOND = (
    408999, 457374, 109440, 228407, 349699, 325375, 28444, 468742, 435333,
    116655, 79113, 74585, 449560, 218396, 427035, 318129, 64523, 117456,
    101947, 365708, 354119, 272556, 238881, 233399, 27956, 181262, 350391,
    313983, 336470, 365859, 455167, 245428, 173553, 469114, 323125, 324367,
    196146, 394025, 374945, 133775, 268160, 123578, 236814, 338287, 446381,
    291628, 419124, 383431, 327484, 295804, 54629, 288549, 188686, 469665,
    278780, 429889, 251318, 144706, 341760, 389219, 380199, 218979, 355588,
    372487, 269749, 125592, 137562, 107799, 367191, 376372, 331108, 464332,
    36463, 364431, 55160, 319223, 333904, 173536, 63119, 272185, 117704,
    515770, 162455, 456075, 21940, 345208, 27347, 144023, 309636, 424157,
    446264, 58920, 63570, 100577, 161316, 377108, 298480, 236833, 365345,
    340683, 271867, 384432, 6255, 233346, 171361, 272432, 364796, 290187,
    369179, 369942, 349870, 418920, 126318, 489137, 203344, 185725, 162466,
    382849, 384328, 108296, 424908, 54551, 329840, 267624, 88742, 382326,
    210383, 193907, 323610,
)
INITIAL = 0x26b383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
STORED = (
    0x598b5a53a858b06689f2f6e3057b4c7becc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0xeaeefc93030765a3dde0279aed9f093ecc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x273c3a04489251afed84e8402d7612d12c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
)
MIDDLE = (
    0x8c8d133401ea70161a972ec5567592f936db29137fd90f29489ce6fb4028c418682dcce5f94873275e95f3a6f3bc6fb554c2d5083f4e157e1dc478bcc21da65573584e74abbc54cb3077a2dca54ee449,
    0xf0a3670c6cbb288d9b647ec5567592f936db29137fd90f29489ce6fb4028c418682dcce5f94873275e95f3a6f3bc6fb554c2d5083f4e157e1dc478bcc21da65573584e74abbc54cb3077a2dca54ee449,
    0x600a8fe5618fb34e72f76fff4b03b88781a7ca7f0a96143f8f4cca328e290d2bdb71f3310bea552225f2bc1489c8189583b1c222b21f0ecc1409f84cfe5d0ba9b65a112910444e51af09eea8c8ceec49,
)
KEEP = ((1, 0),)


def program(m, policy, direct):
    if m < 0 or (direct and m):
        raise ValueError("expected nonnegative delay, or zero for the standalone gate")
    before = () if direct else (TURN,)*(165+60*m) + ROUTE
    return before + SECOND + instructions(2, policy)


def install(a, b, m=0, policy=KEEP, left="0", right="0", *, direct=False):
    """The western stock depends on the requested circuit and policy only."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    west = strip(program(m, tuple(policy), direct))
    if direct:
        x = MIDDLE[0] ^ (a << 11) ^ (b << 556)
        data = f"{x:0640b}"
    else:
        x = INITIAL ^ (a << 221) ^ (b << 518)
        data = f"{x:0650b}"
    return Row(west+data[::-1], -12-len(west), left, right)


def replay(a, b, m=0, policy=KEEP, backend="auto", left="0", right="0", *, direct=False):
    """Check the ordinary orbit and a diagnostic single-cell intervention."""
    policy = tuple(policy)
    row = install(a, b, m, policy, left, right, direct=direct)
    seq = program(m, policy, direct)
    controls = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    first = 0 if direct else 70+20*m
    second = first+43
    pin = (39*first, -1-18*first)
    head = (pin[0], pin[1]-11, 640)
    clocks = [] if direct else [(13*k, -12-6*k, 640) for k in range(165, 166+60*m, 20)]
    slots = [(39*k, -12-18*k, 20) for k in range(second, second+40*len(policy)+1, 40)]
    windows = sorted(controls + clocks + [head] + slots)
    key = 2 if a else b
    result = []
    for f in (0, 1):
        name, data = sample(row, windows, backend, flip=pin if f else None)
        raw = {u: int(s[::-1], 2) for u, s in zip(windows, data)}
        if tuple(raw[u] for u in controls) != seq:
            raise AssertionError(("unread command changed", f))
        if any(raw[u] != STORED[key] for u in clocks):
            raise AssertionError(("eastern memory", f))
        if not direct and raw[head] != MIDDLE[key]:
            raise AssertionError(("first handoff", f))
        if raw[head] % (1 << 20) != seed(1, a):
            raise AssertionError(("first packet", f))
        q = 1
        v = (a ^ f) | b if direct else (1-a if f else a | b)
        history = []
        for j, u in enumerate(slots):
            if raw[u] != seed(q, v):
                raise AssertionError(("Carry packet", f, j, raw[u], seed(q, v)))
            history.append((q, v))
            if j < len(policy):
                q, v = next_pair(*policy[j], q, v)
        result.append(tuple(history))
    return name, pin, (39*second, -1-18*second), tuple(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--slots", type=int, default=1)
    parser.add_argument("--direct", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("a, b, backend, first pin, second pin, ordinary and first-pin-flip histories")
    for i in (0, 1):
        for j in (0, 1):
            print(i, j, replay(i, j, args.delay, KEEP*args.slots, args.backend,
                               direct=args.direct))
