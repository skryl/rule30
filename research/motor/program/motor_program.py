"""Compile any three-input truth table for the 22-tick Rule 30 controller.

Input j selects bit j of the mask. The program depends only on the mask.
An independent three-bit control guards the operation. Optional interventions
are separate runs, after sampling the gate or the result.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.motor.loop import motor_loop as loop
from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer_signal.quick_library_steer_signal import first


BASE = 0x4BB2DA2A27 + (0x406 << 84) + (1 << 165)
SUFFIX = 737
OUTPUT = (396, 164)
GATE = (22, 128)
INTERMEDIATE = (385, 155)
# Entries 0 through 6 are closed controls. The final entry is the separate
# experiment that flips the NAND cell with control 7.
CLOSED_RESETS = (10, 5, 3, 4, 7, 6, 3, 4)
ESCAPE_PASSES = (31, 21, 17, 19, 25, 24, 17, 20)
# A separate compiler for a binary operation followed by a conjunction.
# Offsets 8, 16 and 19 are left clear for the three literal inputs.
CASCADE_PROGRAMS = (
    23712, 2552458, 4521120, 19278486, 17057430, 291466, 19285654, 18234446,
    1375392, 14840458, 4459158, 31852182, 18070, 31726230, 1066646, 521,
)
# The lowest qualifying program for each truth mask. Reproduce with discover().
PROGRAMS = (
     303,   37,  693, 2139,   67, 1185, 3557, 2329,  992,  677,   41, 3442,  299, 2955,  903, 1122,
     323, 1075,  117,  935,  357,   75, 3237, 5491,  587, 1063, 4352, 2629,  413,  553,   45, 1305,
     509,  841,   24,  897,   97,  641, 2321,  247,  520,   33,  425,  531, 2096,  105, 2126,   95,
     982, 1865,  867,    8,  736, 3729,  767,  557,  229, 2805, 2453,    7,  321,  273,  176, 2767,
    1121,  610, 1427, 1136,   27,  297,   25,  149,  805, 1861, 1425,  839, 1186, 1064, 2945, 3283,
     979,  235,  859,  488, 1512, 1249, 2247,  361, 1110, 1387, 5147,  860, 1551,  193, 2423,   23,
     146,  665, 2501, 7571,  944, 1127,  199,  401, 1347, 2089, 2827, 1863,  790,  201,  491,  121,
    1256, 1638,  800,  473,  368,  925,  192,   51, 1255,  467,  507,    9, 1031,   98,  345,  217,
     711,  288,  355,  571,   43, 1575, 5857, 4993, 2165,  437,  169, 2605,  237, 3891, 1001, 1733,
     347, 1213,  511, 1141,  296, 2876, 4825,  833,  809,  418, 1800,  616,  672,  227,  249,  313,
    3158, 1325,  181,  256, 6701, 1008,  421,  264, 2072, 1048,  459,  363,  761, 2762,  233,   39,
     651, 2306,  258,  688, 3709,  595,  539,  162,   40, 3990, 1768,   77, 2059,  343,  240,   71,
     757, 1003, 4333, 1921, 1441,    0, 2664, 3673, 2473,   91, 1389,  945, 2971,  371,  487,  307,
    3865, 1443,   34,  489, 1634,  555, 1260,  232,  873,  265, 2169,  369,  398,  129,  153,  145,
    2667,  792,  815, 4104,  293, 1640,  301,  384, 2433,  569, 1264,  107,  352, 1483,  255,  177,
    1547, 1401,  485,   69,  375,   57,  203,   47, 1489,  837,  128,   19,  123,  171,  185,   17,
)


def program(mask):
    """Return the 13 literal program bits in increasing site order, low first."""
    if not isinstance(mask, int) or not 0 <= mask < 256:
        raise ValueError("expected an eight-bit truth mask")
    return PROGRAMS[mask]


def payload(mask, j, suffix=0):
    """The program starts at 259, the input at 273 and the free suffix at 848."""
    if not isinstance(j, int) or not 0 <= j < 8:
        raise ValueError("expected a three-bit input")
    if not isinstance(suffix, int) or suffix < 0:
        raise ValueError("expected a natural suffix")
    return BASE + (program(mask) << 148) + (j << 162) + (suffix << SUFFIX)


def raw(control, upper):
    """Write the three control bits, leaving sites 259 and above free."""
    if not isinstance(control, int) or not 0 <= control < 8:
        raise ValueError("expected a three-bit control")
    if not isinstance(upper, int) or upper < 0:
        raise ValueError("expected a natural upper word")
    return (0x4BA2DA2A24 + (control & 3) + ((control >> 2) << 28)
            + (0x406 << 84) + (upper << 148))


def _candidate(p, j):
    w = loop.load(BASE + (p << 148) + (j << 162))
    for k in range(18):
        mid = motor.advance(w)
        if (mid >> 54) & 255 != (5 if k in (0, 7) else 53):
            return None
        w = motor.advance(mid)
    # Recognition here only chooses candidates. The replay and Lean proof
    # check the physical readout and alarm separately, beyond the last reset.
    code = (w >> 62) & ((1 << 22) - 1)
    if code == 0x3DA047:
        return 0
    if code in (0x262047, 0x2E2047):
        return 1
    return None


def discover():
    """Search without consulting PROGRAMS, in ascending program order."""
    found = {}
    for p in range(1 << 13):
        mask = 0
        for j in range(8):
            b = _candidate(p, j)
            if b is None:
                break
            mask |= b << j
        else:
            found.setdefault(mask, p)
            if len(found) == 256:
                return tuple(found[k] for k in range(256))
    raise AssertionError(f"missing {256-len(found)} truth masks")


@dataclass(frozen=True)
class Result:
    mask: int
    program: int
    operand: int
    stored: int
    resets: int
    turn_tick: int | None
    signal_tick: int | None
    edit: tuple | None


@dataclass(frozen=True)
class ControlResult:
    control: int
    nand: int
    resets: int
    signal_tick: int | None
    edit: tuple | None


@dataclass(frozen=True)
class _Orbit:
    nand: int
    resets: int
    early: int
    code: int
    decision: int
    alarm: int | None
    intermediate: int
    retained: int
    complement: int


def _physical(row, edit):
    """Direct Rule 30, on the exact cone of site zero through tick 847.

    The launch and intermediate probes all lie in this cone. The fixed
    integer offset maps site i to bit i+847 at every tick.
    """
    x = int(orbits.cone(row, -847, 848)[::-1], 2)
    column = []
    resets = 0
    failed = False
    for t in range(848):
        column.append("1" if (x >> 847) & 1 else "0")
        if t == 22:
            gate = (x >> (847+128)) & 1
            if edit == GATE:
                x ^= 1 << (847+128)
        if t % 22 == 0 and t <= 418 and not failed:
            head = x >> (847 + 19 + t//11)
            failed = head & ((1 << 92)-1) != motor.CRUISE | (loop.FRAME << 30)
            if t and not failed:
                resets += 1
        if t == 385:
            early = (x >> (847+169)) & 1
            intermediate = (x >> (847+155)) & 1
            if edit == INTERMEDIATE:
                x ^= 1 << (847+155)
        if t == 396:
            code = (x >> (847+162)) & 7
            retained = (x >> (847+148)) & 1
            complement = (x >> (847+173)) & 1
            if edit == OUTPUT:
                x ^= 1 << (847+164)
        if t == 550:
            decision = (x >> (847+95)) & 1
        x = (x << 1) ^ (x | (x >> 1))
    return _Orbit(gate, resets, early, code, decision, first("".join(column)),
                  intermediate, retained, complement)


def replay(mask, j, suffix=0, *, edit=None):
    """Compare the arithmetic passes with an independent physical orbit.

    The absence of a finite hit alone does not imply silence. Every
    rejecting trial must also reach the invariant escape prefix.
    """
    if edit not in (None, OUTPUT):
        raise ValueError("the optional edit flips only site 164 at tick 396")
    x = payload(mask, j, suffix)
    w = loop.load(x)
    expected = (mask >> j) & 1
    turn = expected and edit is None
    for n in range(50):
        if n % 2 == 0 and n <= 36:
            assert w & loop.MASK == loop.FRAME
        if n % 2 == 1 and n <= 35:
            assert (w >> 54) & 255 == (5 if n in (1, 15) else 53)
        if n == 36:
            assert (w >> 77) & 7 == 3 + expected
            if edit:
                w ^= 1 << 79
        if n == 37:
            assert (w >> 54) & 255 == 0x85
        if n == 48 and not turn:
            assert w % 4 == 2
            break
        if n == 49:
            assert turn and w % 128 == 83 and motor.trigger(w)
            break
        assert not motor.trigger(w)
        w = motor.advance(w)
    obs = _physical(motor.seed(loop.load(x)), edit)
    assert obs.nand == 0 and obs.resets == 18
    assert obs.code in (3, 4) and obs.code >> 2 == obs.early
    assert obs.early == expected
    assert obs.decision == turn
    assert obs.alarm == (847 if turn else None)
    return Result(mask, program(mask), j, obs.early, 18, 550 if turn else None, obs.alarm, edit)


def closed(control, upper, *, edit=None):
    """Check any upper word on a closed branch or after the single NAND flip."""
    x = raw(control, upper)
    if edit != (GATE if control == 7 else None):
        raise ValueError("closing control 7 requires exactly the NAND flip")
    w = loop.load(x)
    resets = CLOSED_RESETS[control]
    for n in range(ESCAPE_PASSES[control]):
        if n == 2:
            assert (w >> 77) & 1 == (control != 7)
            if edit:
                w ^= 1 << 77
        if n % 2 == 0 and n <= 2*(resets+1):
            assert (w & loop.MASK == loop.FRAME) == (n <= 2*resets)
        assert not motor.trigger(w)
        w = motor.advance(w)
    assert w % 4 == 2
    obs = _physical(motor.seed(loop.load(x)), edit)
    assert obs.nand == (control != 7)
    assert obs.resets == resets and obs.alarm is None
    return ControlResult(control, obs.nand, obs.resets, obs.alarm, edit)


def controlled(mask, j, control, suffix=0, *, edit=None):
    """Run the NAND-guarded lookup, with an optional diagnostic at the first reset."""
    x = payload(mask, j, suffix)
    if control == 7 and edit is None:
        assert raw(control, x >> 148) == x
        result = replay(mask, j, suffix)
        return ControlResult(control, 0, result.resets, result.signal_tick, None)
    return closed(control, x >> 148, edit=edit)


def _cascade_field(p, j, c):
    return p + (c << 8) + ((j & 1) << 16) + ((j >> 1) << 19)


def cascade_payload(mask, j, c, suffix=0):
    """Encode f, its two input bits and a separate memory bit c."""
    if not isinstance(mask, int) or not 0 <= mask < 16:
        raise ValueError("expected a four-bit binary function mask")
    if not isinstance(j, int) or not 0 <= j < 4:
        raise ValueError("expected a two-bit input")
    if not isinstance(c, int) or c not in (0, 1):
        raise ValueError("expected a single memory bit")
    if not isinstance(suffix, int) or suffix < 0:
        raise ValueError("expected a natural suffix")
    field = _cascade_field(CASCADE_PROGRAMS[mask], j, c)
    return raw(7, field) + (suffix << SUFFIX)


def _cascade_trial(x, c):
    """Return the first gate if all tests, including the intervention, pass."""
    w = loop.load(x)
    for n in range(35):
        if n % 2 and (w >> 54) & 255 != (5 if n in (1, 15) else 53):
            return None
        w = motor.advance(w)
    if (w >> 54) & 255 != 53:
        return None
    gate = (w >> 71) & 1
    for edit in (0, 1):
        f = gate ^ edit
        y = motor.advance(w ^ (edit << 71))
        if (y & loop.MASK != loop.FRAME or (y >> 63) & 1 != f
                or (y >> 79) & 1 != f & c or (y >> 88) & 1 != 1-c):
            return None
        for n in range(36, 55):
            if n == 37 and (y >> 54) & 255 != (133 if f else 101):
                return None
            if n == 49 and f & c:
                if y % 128 != 83:
                    return None
                break
            if motor.trigger(y):
                return None
            if n == 54 and y % 4 != 2:
                return None
            y = motor.advance(y)
    return gate


def discover_cascade():
    """Rebuild the table from six low prefixes and all 11 free upper bits."""
    found = {}
    for high in range(1 << 11):
        slots = ((high & 15) << 12) + (((high >> 4) & 3) << 17) + ((high >> 6) << 20)
        for low in (0x209, 0x28A, 0x696, 0xA96, 0xC4E, 0xCA0):
            p = slots + low
            mask = 0
            for j in range(4):
                gate = _cascade_trial(raw(7, _cascade_field(p, j, 0)), 0)
                if gate is None or _cascade_trial(raw(7, _cascade_field(p, j, 1)), 1) != gate:
                    break
                mask |= gate << j
            else:
                found.setdefault(mask, p)
                if len(found) == 16:
                    return tuple(found[i] for i in range(16))
    raise AssertionError(f"missing {16-len(found)} binary functions")


@dataclass(frozen=True)
class CascadeResult:
    mask: int
    operand: int
    memory: int
    computed: int
    retained: int
    stored: int
    complement: int
    resets: int
    signal_tick: int | None
    edit: tuple | None


def cascade(mask, j, c, suffix=0, *, edit=None, control=7):
    """Compute f(j), retain a copy and store f(j) AND c. Report the product."""
    x = cascade_payload(mask, j, c, suffix)
    if control != 7:
        return closed(control, x >> 148, edit=edit)
    if edit not in (None, INTERMEDIATE):
        raise ValueError("the cascade edit flips only site 155 at tick 385")
    computed = (mask >> j) & 1
    assert _cascade_trial(x, c) == computed
    obs = _physical(motor.seed(loop.load(x)), edit)
    assert obs.nand == 0 and obs.resets == 18
    assert obs.intermediate == computed
    assert obs.retained == computed ^ int(edit is not None)
    assert obs.complement == 1-c
    assert obs.code >> 2 == obs.decision == obs.retained & c
    assert obs.alarm == (847 if obs.decision else None)
    return CascadeResult(mask, j, c, computed, obs.retained, obs.code >> 2,
                         obs.complement, obs.resets, obs.alarm, edit)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mask", nargs="?", type=lambda s: int(s, 0))
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--control", type=int, choices=range(8))
    parser.add_argument("--cascade", action="store_true")
    parser.add_argument("--diagnostics", action="store_true")
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.mask is None:
        args.mask = 0x6 if args.cascade else 0x96
    if args.cascade:
        if args.search:
            assert discover_cascade() == CASCADE_PROGRAMS
            print("Recovered all 16 binary functions.")
        r = 7 if args.control is None else args.control
        if args.diagnostics and r != 7:
            parser.error("the cascade diagnostic requires control 7")
        for edit in ([None, INTERMEDIATE] if args.diagnostics else [None]):
            for j in range(4):
                for c in (0, 1):
                    print(cascade(args.mask, j, c, args.suffix, edit=edit, control=r))
        return
    if args.search:
        table = discover()
        assert table == PROGRAMS
        print(f"Recovered all {len(table)} masks by program {max(table)}.")
    if args.control is not None:
        if args.diagnostics and args.control != 7:
            parser.error("the NAND flip applies to control 7")
        for j in range(8):
            print(j, controlled(args.mask, j, args.control, args.suffix))
        if args.diagnostics:
            print("Separate flips at tick 22")
            for j in range(8):
                print(j, controlled(args.mask, j, 7, args.suffix, edit=GATE))
        return
    for j in range(8):
        print(replay(args.mask, j, args.suffix))
    if args.diagnostics:
        print("Separate flips at tick 396")
        for j in range(8):
            print(replay(args.mask, j, args.suffix, edit=OUTPUT))


if __name__ == "__main__":
    main()
