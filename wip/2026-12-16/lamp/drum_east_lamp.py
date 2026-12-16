"""A genuine block-2 Pitch lamp returns through a two-entry FIFO."""

from argparse import ArgumentParser

from drum_east_connect import ROUTE
from drum_mirror_stream import strip
from drum_pitch_carry import TURN, seed
from orbits import sample
from rule30 import Row


TRANSPORT = (
    290592, 458435, 481572, 109175, 333991, 53967, 420938, 279076, 309420,
    99000, 106461, 287815, 66438, 448474, 458459, 363981, 98932, 431566,
    422532, 131994, 179069, 58188, 387674, 462641, 89313, 281281, 305842,
    88094, 420915, 342239, 308851, 203340, 218586, 138788, 210589, 395378,
    425349, 469001, 516879, 326959, 139411, 111511, 110717, 426576, 436305,
    375771, 289289, 154627, 22934, 358964, 89894, 139265, 108774, 377281,
    344680, 301643, 269802, 495679, 58704, 86519, 326468, 144511, 116781,
    167762, 347104, 502760, 51581, 154765, 436208, 294645, 119668, 386239,
    167032, 180342, 133984, 176874, 414904, 381600, 109996, 104565, 144332,
    321856, 426380, 403358, 87227, 363850, 104732, 142336, 325032, 56309,
    507399, 123955, 336373, 185327, 311226, 271846, 380660, 102803, 405716,
    278444, 466266, 335228, 357074, 342472, 376058, 442264, 119142, 326369,
    389215, 179351, 123014, 128613, 518739, 263796, 481103, 364019, 87396,
    132965, 268830, 251304, 464978, 110347, 267748, 278538, 421743, 105624,
    451543, 126627, 178657, 381326, 495687, 298753, 422676, 173129, 369697,
    287280, 233337, 465280, 516940, 335751, 37169, 458793, 232927, 176360,
    410510, 440849, 254803, 270783, 354061, 493287, 344566, 391975, 383218,
    67620, 281224, 137831, 246399, 183832, 321627, 489597, 308729, 312184,
    382247, 118032, 313379, 104638, 324813, 390213, 125456, 319234, 95889,
    267528, 104676, 41432, 288344, 311148, 219458, 126598, 209861, 173763,
    112998, 266811, 85993, 116929, 137691, 99955, 313854, 270704, 456143,
    348601, 465882, 329222, 53954, 443622, 133678, 179267, 437870, 436535,
    228567, 298469, 132260, 457872, 391065, 119247, 248706, 417095, 88435,
    506689, 445466, 102796, 382424, 459424, 323740, 117607, 366974, 398056,
    108970, 350259, 499904, 82966, 380068, 442202, 239442, 192452, 439974,
    218587, 116143, 132440, 97070, 231416, 87557, 465883, 453139, 365602,
    99699, 119649, 219768, 365847, 154955, 502492, 490904, 434252, 247199,
    313436, 69083, 469012, 172214, 20540, 128469, 190407, 100257, 377772,
    435705, 67264, 241141, 108539, 154626, 171568, 284580, 416554, 181897,
    378630, 437607, 444800, 316774, 139313, 343836, 369813, 335392, 453299,
    139410, 162510, 308274, 363618, 279022,
)
SCRIPT = ROUTE + (TURN,)*15 + TRANSPORT + (TURN,)*325
PRIME = (TURN,)*225
INITIAL = 0x1a9b11b16b1fc77a6b383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
PHASES = (
    0x2d6a4d62608ae598b5a53a858b06689f2f6e3057b4c7becc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x1e44e2c0ffca50eaeefc93030765a3dde0279aed9f093ecc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0xb2b4a24c9d0273c3a04489251afed84e8402d7612d12c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x1b16b1fc77a6b383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
)


def install(a, b, slots, right="0"):
    if a not in (0, 1) or b not in (0, 1) or slots <= 0:
        raise ValueError("expected two bits and a positive slot count")
    west = strip(PRIME+SCRIPT*slots)
    z = INITIAL ^ (a << 221) ^ ((1-b) << 231)
    return Row(west+f"{z:0710b}"[::-1], -12-len(west), "0", right)


def replay(a, b, slots=4, backend="auto", right="0", *, lamps=(), writes=""):
    """An unedited orbit unless diagnostic changes are specified."""
    if len(writes) > slots or set(writes) - set("01") or any(j not in range(slots) for j in lamps):
        raise ValueError("invalid intervention")
    row = install(a, b, slots, right)
    seq = PRIME + SCRIPT*slots
    commands = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    states = [(2925+8580*j, -1362-3960*j, 690) for j in range(slots+1)]
    heads = [(3510+8580*j, -1632-3960*j, 20) for j in range(slots)]
    sources = [(3596+8580*j, -1657-3960*j, 1) for j in range(slots)]
    ports = [(10452+8580*j, -4319-3960*j, 1) for j in range(slots)]
    windows = sorted(commands + states + heads + sources + ports)
    expected = [(a, b)]
    flips = []
    for j in range(slots):
        if j in lamps:
            flips.append(sources[j][:2])
            a ^= 1
        v = int(writes[j]) if j < len(writes) else a
        if v != a:
            flips.append(ports[j][:2])
        a, b = b, v
        expected.append((a, b))
    name, data = sample(row, windows, backend, flips=flips)
    raw = {u: int(s[::-1], 2) for u, s in zip(windows, data)}
    if tuple(raw[u] for u in commands) != seq:
        raise AssertionError("western stock changed")
    for j, (a, b) in enumerate(expected):
        if raw[states[j]] != PHASES[2*a+1-b]:
            raise AssertionError(("store", j, a, b))
        if j < slots:
            if raw[heads[j]] != seed(1, a) or raw[sources[j]] != a:
                raise AssertionError(("packet or lamp", j, a))
            if raw[ports[j]] != a ^ (j in lamps):
                raise AssertionError(("port", j))
    return name, "".join(str(raw[u]) for u in sources), "".join(str(raw[u]) for u in ports), tuple(expected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--flip", type=int, action="append", default=[])
    parser.add_argument("--writes", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("backend, lamp trace, port trace, pair history")
    for i in (0, 1):
        for j in (0, 1):
            print(replay(i, j, args.slots, args.backend, lamps=args.flip, writes=args.writes))

