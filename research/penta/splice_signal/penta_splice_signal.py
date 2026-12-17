"""Stationary two-zero alarm for every periodic one-register Chime source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.flare.pin.flare_pin import KEY as APERTURE, place, prepare
from research.general.orbits.orbits import cone, first, sample
from research.penta.splice.penta_splice import bits, CLOCK
from research.penta.splice_bell.penta_splice_bell import install, pair
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

KEY = (6569, 63785)
REST = (484843, CLOCK)


def layout(r):
    """One period of r mode-operand pairs. Dates start at tick zero."""
    if r <= 0:
        raise ValueError("the source needs at least one pair of commands")
    when = 390*r+134
    where = place(when)
    start = where+174*r+57
    return start, when, where, when+2*where-3


def outcome(test, p, c):
    """A high test returns the empty tape. Otherwise regenerate two heads."""
    return None if (test >> (2*p+c)) & 1 else c ^ (1-p)


def before(b, d):
    return 2-b if d is None else 3+d


def action(test, p, next_bit):
    """The five images agree with Signal.action, including unused states."""
    def image(v):
        d = None if v & 128 else outcome(test, p, (v >> 5) & 1)
        return before(next_bit, d)
    return tuple(map(image, PACKETS))


def western(program, test=8, backend="auto"):
    """Encode the table without knowing either initial or intermediate data."""
    r = len(program)
    start = layout(r)[0]
    if test not in range(16) or any(p not in (0, 1) or b not in (0, 1) for p, b in program):
        raise ValueError("expected a four-bit test and a period of binary pairs")

    # Ten final turns and 92 + 190 cells per operation, twice per table.
    origin = place(4)-3
    wall = prepare(50 << 1, 4)
    tape = cone(wall, origin-(start-13-190-564*r), origin)

    def put(tape, q, width=19):
        return inverse(13, tape+bits(_evolve(q, 13), width), backend)

    def mapped(tape, f):
        for q in reversed(tuple(codes(compile_map(f)))):
            tape = put(tape, q)
        return tape

    tape = mapped(tape, tuple(3+((v >> 3) & 1) for v in PACKETS))
    for i in reversed(range(2*r)):
        p, b = program[i % r]
        tape = mapped(tape, action(test, p, program[(i+1) % r][1]))
        for q in (CLOCK, CLOCK, REST[b]):
            tape = put(tape, q)
        tape = put(tape, KEY[b]+(2 << 16), 18)[:-2]
        tape = put(tape, CLOCK+(b << 18))
    assert len(tape) == start-13
    return tape


def table(program, test=8):
    def app(p, b, d):
        new = outcome(test, p, b | d)
        return "" if new is None else pair(new)
    return tuple(app(p, b, d) for p, b in program for d in (1, 0))


def requests(r):
    start, when, where, _ = layout(r)
    for i in range(2*r):
        t, a = 195*i, start-87*i
        yield t, a-1, 9
        yield t+1, a+6, 1
        yield t+13, a-22, 19
        yield t+65, a-27, 8
    yield 390*r, start-174*r, 8
    yield when, where-9, 10


class Reading(NamedTuple):
    states: list
    wires: list
    empty_step: int | None
    first_pair: int | None


def replay(program, tape, d, test=8, *, edit=None, backend="auto", full=True, east=""):
    """Match every source head and flag on one orbit. A flip is diagnostic only."""
    r = len(program)
    start, _, _, due = layout(r)
    if d not in (0, 1) or (edit is not None and edit not in range(2*r)):
        raise ValueError("expected a data bit and an optional valid wire index")
    flip = None if edit is None else (195*edit+13, start-87*edit-4)
    x = install(tape, d, east)
    name, words = sample(x, requests(r), backend, flip=flip)
    rules, w = table(program, test), pair(d)
    states, wires, empty = [d], [], None
    for i in range(2*r):
        p, b = program[i % r]
        begin, odd, cmd, pulse = words[4*i:4*i+4]
        assert begin == str(b)+bits(PACKETS[before(b, d)], 8)
        assert int(begin[4]) == (d is None)
        raw = 0 if d is None else b | d
        assert cmd == bits(KEY[b]+(2 << 16)+(raw << 18), 19)
        if d is None:
            if i == edit:
                raise ValueError("only a live generated command can be edited")
            assert not w
            c = None
        else:
            # The runner samples the original cell before applying the flip.
            c = raw ^ (i == edit)
            d = outcome(test, p, c)
            for j, head in enumerate((begin[-1], odd)):
                assert head == w[0]
                app = rules[(2*i+j) % len(rules)]
                if i == edit:
                    app = "" if d is None else pair(d)
                w = w[1:]+(app if head == "1" else "")
            assert w == ("" if d is None else pair(d))
            if not w:
                empty = 2*(i+1)
        assert pulse == bits(PACKETS[4 if c is None else 2+c], 8)
        states.append(d)
        wires.append(c)
    assert words[-2] == bits(PACKETS[before(program[0][1], d)], 8)
    assert words[-1] == APERTURE+str(int(d is None))
    tick = None
    if full:
        _, tick = first(x, "00", due, name, site=2, vertical=True, flip=flip)
        assert tick == (due if d is None else None)
    return Reading(states, wires, empty, tick)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("period", nargs="+", metavar="PB", help="mode and operand")
    parser.add_argument("--test", type=int, default=8, help="mask indexed by 2*mode+wire")
    parser.add_argument("--data", type=int, default=0)
    parser.add_argument("--edit", type=int, help="toggle a generated command after sampling")
    parser.add_argument("--reserve", action="store_true", help="repeat the period twice before mounting")
    parser.add_argument("--quick", action="store_true", help="stop after observing the receiver port")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if any(s not in ("00", "01", "10", "11") for s in args.period):
        parser.error("operations are 00, 01, 10 or 11")
    p = [tuple(map(int, s)) for s in args.period]*(2 if args.reserve else 1)
    if args.reserve and args.edit is not None and args.edit >= len(p):
        parser.error("reserve covers edits in the first two passes")
    print("start, opening, port, deadline", layout(len(p)))
    result = replay(p, western(p, args.test, args.backend), args.data, args.test,
                    edit=args.edit, backend=args.backend, full=not args.quick)
    print("register", result.states, "wire", result.wires)
    print("empty step in mounted passes", result.empty_step)
    print("first 00 ends", result.first_pair if not args.quick else "unchecked")


if __name__ == "__main__":
    main()
