"""A genuine block-2 Pitch lamp and the pending bit drive a Boolean write."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_connect.drum_east_connect import ROUTE
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import TURN, seed
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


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

# Gate g has output bit 2*lamp+pending of g. Only these six of the
# 660 commands in each slot depend on the selected truth table.
GATES = (
    (103740, 420958, 396240, 427580, 514428, 86816),
    (231120, 269729, 117138, 173335, 290711, 285808),
    (170244, 87480, 424496, 118400, 402472, 284890),
    (53466, 171957, 438981, 378996, 370459, 173168),
    (27476, 383813, 169966, 421705, 401471, 99674),
    (70292, 386412, 367140, 443571, 457875, 444232),
    (377894, 64296, 439790, 439458, 108103, 269471),
    (284713, 479290, 267773, 192069, 480652, 49953),
    (325530, 513529, 454515, 287637, 383016, 198021),
    (312977, 181510, 171946, 174661, 455121, 283916),
    (464390, 490766, 42991, 118321, 281901, 323610),
    (428085, 328427, 99968, 145380, 321606, 70320),
    TRANSPORT[-6:],
    (62589, 362944, 167011, 151765, 173386, 284890),
    (247406, 349067, 183852, 366178, 469086, 481600),
    (357382, 428334, 343720, 171715, 182184, 173168),
)
# L and H admit a fresh zero or one on the intervening Pitch pin.
# Only the first of these six commands changes with the new bit.
# The remaining five choose COPY or NOT after that pin is visible.
FOLLOW = (85078, 457616, 437628, 439689, 356931)
REVERSE = (479245, 141897, 171451, 21680, 106628)
# U and V expose the same low and high pins, then feed the addressed
# XOR instead of replacing the current front outright.
CONTROL = (347850, 26734, 413005, 312270, 192090)
CONTROL_FLIP = (329563, 348790, 388551, 484840, 377542)
# P and Q write the new pin XOR the product of the two old bits.
PARITY = (131798, 381641, 395926, 167350, 332602)
PARITY_FLIP = (114502, 311830, 189115, 365133, 309336)
ENTRY = {"L": (412547,) + FOLLOW, "H": (409716,) + FOLLOW,
         "l": (412547,) + REVERSE, "h": (409716,) + REVERSE,
         "U": (412547,) + CONTROL, "V": (409716,) + CONTROL,
         "u": (412547,) + CONTROL_FLIP, "v": (409716,) + CONTROL_FLIP,
         "P": (412547,) + PARITY, "Q": (409716,) + PARITY,
         "p": (412547,) + PARITY_FLIP, "q": (409716,) + PARITY_FLIP}
COPY = 12
NAND = 7
INITIAL = 0x1a9b11b16b1fc77a6b383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449
PHASES = (
    0x2d6a4d62608ae598b5a53a858b06689f2f6e3057b4c7becc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x1e44e2c0ffca50eaeefc93030765a3dde0279aed9f093ecc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0xb2b4a24c9d0273c3a04489251afed84e8402d7612d12c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x1b16b1fc77a6b383af54d6bfc6611362cd61f60b343112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
)


def commands(program, waits=()):
    """Compile the western control without knowing either input bit."""
    if not program or any(g not in range(16) and g not in ENTRY for g in program):
        raise ValueError("expected hex gates, L/H inputs, U/V controls or P/Q writes")
    if waits and (len(waits) != len(program) or any(not isinstance(n, int) or n < 0 for n in waits)):
        raise ValueError("expected one nonnegative wait count per slot")
    seq = list(PRIME)
    for j, g in enumerate(program):
        seq.extend(SCRIPT[:329])
        seq.extend(ENTRY[g] if g in ENTRY else GATES[g])
        seq.extend(SCRIPT[335:])
        if waits:
            seq.extend((TURN,)*(300*waits[j]))
    return tuple(seq)


@lru_cache(maxsize=8)
def stock(seq, backend):
    """Batch all 13-tick inversions, with the original strip as a reference."""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return strip(seq)
    return load(seq, "", backend)


@lru_cache(maxsize=8)
def packet(a, b, c):
    """The three-record word at the incoming pin, before any edit."""
    z = PHASES[2*a+1-b]
    for q in SCRIPT[:329] + ENTRY["LH"[c]][:1]:
        z = _evolve((z << 19) | q, 13)
    return z % (1 << 720)


def compile_inputs(n, read, waits, backend, alphabet):
    """Use a low/high letter pair or a sequence of pairs and binary gates."""
    pairs = (alphabet,)*n if isinstance(alphabet, str) else alphabet
    if len(pairs) != n or any(pair not in ("LH", "UV", "PQ") and
                              not (isinstance(pair, int) and pair in range(16)) for pair in pairs):
        raise ValueError("expected a low/high letter pair or a gate per slot")
    if waits and (len(waits) != n or any(not isinstance(k, int) or k < 0 for k in waits)):
        raise ValueError("expected one nonnegative wait count per input")
    seq = PRIME
    result = []
    for j, pair in enumerate(pairs):
        prefix = seq + SCRIPT[:329]
        if isinstance(pair, int):
            result.append(pair)
            entry = GATES[pair]
        else:
            trial = stock(prefix + ENTRY["L"][:1], backend)
            invert = int(trial[11])
            key = pair[read(j, trial) ^ invert]
            result.append(key.lower() if invert else key)
            entry = ENTRY[result[-1]]
        if j+1 < n:
            seq = prefix + entry + SCRIPT[335:]
            if waits:
                seq += (TURN,)*(300*waits[j])
    return tuple(result)


def literal_program(data, waits=(), backend="auto", *, controlled=False, archive=False):
    """Compile an input tape whose individual raw western sites read data.

    The sign of the next input is fixed using only the earlier commands.
    A lowercase letter selects the inverse route after the pin.
    """
    if controlled and archive:
        raise ValueError("choose one input mode")
    if not data or set(data) - set("01"):
        raise ValueError("expected a nonempty bit string")
    alphabet = "PQ" if archive else "UV" if controlled else "LH"
    return compile_inputs(len(data), lambda j, _: int(data[j]), waits, backend, alphabet)


def literal_sites(n, waits=()):
    """Initial physical positions on the incoming pin rays."""
    x = -10546
    for j in range(n):
        yield x
        x -= 12540 + (5700*waits[j] if waits else 0)


def initial_pair(a, b):
    """The common eastern seed, with just the two startup bits assigned."""
    z = INITIAL ^ (a << 221) ^ ((1-b) << 231)
    return f"{z:0710b}"[::-1]


def install(a, b, slots, right="0", *, program=None, waits=(), backend="auto"):
    if a not in (0, 1) or b not in (0, 1) or slots <= 0:
        raise ValueError("expected two bits and a positive slot count")
    if program is None:
        program = (COPY,)*slots
    if len(program) != slots:
        raise ValueError("expected one gate per slot")
    west = stock(commands(program, waits), backend)
    return Row(west+initial_pair(a, b), -12-len(west), "0", right)


def replay(a, b, slots=4, backend="auto", right="0", *, lamps=(), writes="", program=None,
           waits=(), pins=()):
    """An unedited orbit unless diagnostic changes are specified."""
    if len(writes) > slots or set(writes) - set("01") or any(j not in range(slots) for j in lamps):
        raise ValueError("invalid intervention")
    if program is None:
        program = (COPY,)*slots
    row = install(a, b, slots, right, program=program, waits=waits, backend=backend)
    if (any(program[j] in ENTRY for j in lamps) or
            any(j not in range(slots) or program[j] not in ENTRY for j in pins)):
        raise ValueError("use lamps for gates and pins for L/H, U/V or P/Q inputs")
    seq = commands(program, waits)
    command_windows = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    starts = [0]
    for n in waits or (0,)*slots:
        starts.append(starts[-1]+660+300*n)
    states = [(2925+13*k, -1362-6*k, 690) for k in starts]
    heads = [(3510+13*k, -1632-6*k, 20) for k in starts[:-1]]
    sources = [(3596+13*k, -1657-6*k, 1) for k in starts[:-1]]
    ports = [(10452+13*k, -4319-6*k, 1) for k in starts[:-1]]
    stored = [(11505+13*k, -4804-6*k, 1) for k in starts[:-1]]
    offers = {j: (7215+13*k, -3342-6*k, 720) for j, k in enumerate(starts[:-1])
              if program[j] in ENTRY}
    generated = {}
    for j, (t, x, _) in offers.items():
        if program[j].upper() in "PQ":
            offset = 32 + int(program[j].islower())
            generated[j] = (t+offset, x+11+offset, 1)
    windows = sorted(command_windows + states + heads + sources + ports + stored +
                     list(offers.values()) + list(generated.values()))
    expected = [(a, b)]
    flips = []
    computed = []
    for j, gate in enumerate(program):
        if j in lamps:
            flips.append(sources[j][:2])
            a ^= 1
        if gate in ENTRY:
            if j in pins:
                flips.append((offers[j][0], offers[j][1]+11))
            delivered = int((gate.upper() in "HVQ") ^ (j in pins) ^ gate.islower())
            if gate.upper() in "UV":
                result = a ^ (b & delivered)
            elif gate.upper() in "PQ":
                result = delivered ^ (a & b)
            else:
                result = delivered
        else:
            result = (gate >> (2*a+b)) & 1
        computed.append(result)
        v = int(writes[j]) if j < len(writes) else result
        if v != result:
            flips.append(ports[j][:2])
        a, b = b, v
        expected.append((a, b))
    name, data = sample(row, windows, backend, flips=flips)
    raw = {u: int(s[::-1], 2) for u, s in zip(windows, data)}
    if tuple(raw[u] for u in command_windows) != seq:
        raise AssertionError("western stock changed")
    for j, (a, b) in enumerate(expected):
        if raw[states[j]] != PHASES[2*a+1-b]:
            raise AssertionError(("store", j, a, b))
        if j and raw[stored[j-1]] != b:
            raise AssertionError(("readback", j-1, b))
        if j < slots:
            if raw[heads[j]] != seed(1, a) or raw[sources[j]] != a:
                raise AssertionError(("packet or lamp", j, a))
            if j in offers:
                z = raw[offers[j]]
                c = int(program[j].upper() in "HVQ")
                if (z != packet(a, b, c) or
                        tuple((z >> k) & 1 for k in (94, 67, 11)) != (a, b, c)):
                    raise AssertionError(("input triple", j))
            if j in generated and raw[generated[j]] != computed[j]:
                raise AssertionError(("outgoing ray", j))
            if raw[ports[j]] != computed[j]:
                raise AssertionError(("port", j))
    return name, "".join(str(raw[u]) for u in sources), "".join(str(raw[u]) for u in ports), tuple(expected)


def literal_replay(data, a=0, b=0, waits=(), backend="auto", right="0", *, controlled=False, archive=False):
    """Check all literal input cells and their two-slot pin and lamp returns."""
    program = literal_program(data, waits, backend, controlled=controlled,
                              archive=archive) + (COPY, COPY)
    schedule = tuple(waits)+(0, 0) if waits else ()
    row = install(a, b, len(program), right, program=program, waits=schedule, backend=backend)
    source = "".join(str(row[i]) for i in literal_sites(len(data), waits))
    name, lamps, ports, states = replay(a, b, len(program), backend, right, program=program,
                                       waits=schedule)
    answers = [a, b]
    for bit in map(int, data):
        if controlled:
            answers.append(answers[-2] ^ (answers[-1] & bit))
        elif archive:
            answers.append(bit ^ (answers[-2] & answers[-1]))
        else:
            answers.append(bit)
    if source != data or lamps != "".join(map(str, answers)) or lamps[2:] != ports[:-2]:
        raise AssertionError(("literal returns", source, data, lamps, ports))
    return name, "".join(program[:-2]), source, lamps, states


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--payload", help="literal western input bits, e.g. 001101")
    parser.add_argument("--controlled", action="store_true",
                        help="use payload as controls, starting from pair 01")
    parser.add_argument("--program", help="hex gates or L/H, U/V, P/Q inputs, lowercase to invert")
    parser.add_argument("--waits", nargs="+", type=int, default=(),
                        help="counts of 100-block pauses after each slot")
    parser.add_argument("--flip", type=int, action="append", default=[])
    parser.add_argument("--pin", type=int, action="append", default=[])
    parser.add_argument("--writes", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.payload is not None:
        if args.program is not None or args.pin or args.flip or args.writes:
            parser.error("use --program to run interventions")
        print("backend, calibrated inputs, raw input, lamps, pair history")
        print(literal_replay(args.payload, b=int(args.controlled), waits=args.waits,
                             backend=args.backend, controlled=args.controlled))
        raise SystemExit
    if args.controlled:
        parser.error("--controlled requires --payload")
    gates = None if args.program is None else tuple(c if c in ENTRY else int(c, 16) for c in args.program)
    slots = args.slots if gates is None else len(gates)
    print("backend, lamp trace, port trace, pair history")
    for i in (0, 1):
        for j in (0, 1):
            print(replay(i, j, slots, args.backend, lamps=args.flip, writes=args.writes,
                         program=gates, waits=args.waits, pins=args.pin))
