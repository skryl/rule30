"""Follow a loop, its two-bit arithmetic and the optional fixed zero detector."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_dock as dock
from research.general.lamp_stop import carrier29_rim_quarter as q
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import _inverse

AGES = (0, 3, 7, 8, 11, 12, 21, 24, 26, 34, 40, 44)
# Only these three prefixes occur after an integral number of rounds.
MODES = {"21": "A", "20": "B", "12": "C"}


class State(NamedTuple):
    flag: int
    pair: int


class Report(NamedTuple):
    engine: str
    start: int
    lag: int
    rounds: tuple[State, ...]
    mode: str
    terminal: dict[int, State]
    probe: int | None
    alarm_date: int | None
    hits: tuple[int, ...]


def _clock(columns, n):
    """Represent an OR trit by its effective pair in the native inverse."""
    a, b = columns
    return "".join(str(2*((a >> i) & 1)+((b >> i) & 1)) for i in range(n))


def _word(state):
    if state.flag not in (0, 1) or state.pair not in range(4):
        raise ValueError("expected a bit and an integer in 0 through 3")
    return f"{136+(state.flag << 8)+(state.pair << 9):011b}"


@lru_cache(maxsize=3)
def _station(size):
    """Construct the stationary zero test from the input length alone."""
    pre = 6+488*size
    ticks = pre+q.base(1)+8
    # First eight output trits 12201212. Pair digit 2 = trit 1 and
    # pair digit 1 = trit 2 with an arbitrary right cell.
    payload = _inverse(dock.terminal(ticks).data, 8, "21102121")
    payload += _word(State(1, 1))
    patch = _inverse(payload, q.base(1), _clock(q.idle(1), q.base(1)))
    patch += q.phase(1)+q.driver()
    return _inverse(patch, pre, _clock(q.reg.drive(23+5*size, pre), pre))


def layout(bits, phase=1, state=State(1, 1), *, alarm=False):
    """Return the actual row and the starting site of the pair's high bit."""
    src = q.counter.board(binary(bits))
    size = len(bits)
    pre = 6+488*size
    site = pre+q.base(phase)-q.counter.port(size)-9717-10
    if alarm:
        if phase != 1 or state != (1, 1):
            raise ValueError("the zero detector uses phase, flag and pair all set to one")
        prefix = _station(size)
        ticks = pre+q.base(1)+8
        site = dock.port(ticks)-8
        return Row(prefix+src.data, dock.limit(ticks), "01", src.right), site
    boot = q.reg.preload_columns(q.idle(phase), q.base(phase), _word(state))
    patch = q.reg.preload(23+5*size, pre, boot+q.phase(phase)+q.driver())
    return Row(patch+src.data, src.start-len(patch), src.left, src.right), site


def observe(bits, phase=1, state=State(1, 1), *, edit=None, alarm=False, backend="auto"):
    """Read 13-cell windows, locating the first departure from the idle 00.

    An optional (relative tick, ray offset) edit acts just after that tick
    has been recorded, with ray 8 the flag and rays 9, 10 the pair.
    """
    row, site = layout(bits, phase, state, alarm=alarm)
    start = 6+488*len(bits)+q.base(phase)
    bound = (((len(bits)+1)//2)+1)//2
    windows = [(start+t, site+t, 13) for i in range(bound+1)
               for t in range(116*i, 116*i+45)]
    date = None
    if alarm:
        date = dock.date(start+8)
        windows += [(t, dock.SITE, len(dock.MARKER)) for t in range(date-1, date+2)]
    flip = None
    if edit is not None:
        t, ray = edit
        if t < 0 or t > 116*bound+44 or ray not in (8, 9, 10):
            raise ValueError("edit outside the sampled register")
        flip = start+t, site+t+10-ray
    engine, raw = sample(row, windows, backend, flip=flip)
    hits = tuple(t for (t, _, w), s in zip(windows, raw)
                 if w != 13 and s == dock.MARKER)
    lag = next(i for i in range(bound+1) if raw[45*i][-2:] != "00")

    def read(index):
        word = raw[index]
        return State(int(word[2]), int(word[:2], 2))

    rounds = tuple(read(45*i) for i in range(0, lag+1, 4))
    terminal = {}
    mode = ""
    if lag % 4 == 0:
        first = 45*lag
        marker = "".join(str(min(2, int(raw[first+i][-2:], 2))) for i in range(2))
        mode = MODES[marker]
        terminal = {age: read(first+age) for age in AGES}
    return Report(engine, start, lag, rounds, mode, terminal,
                  int(raw[8][0]) if alarm else None, date, hits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="each input one contributes one, or sixteen with --repeat")
    parser.add_argument("--repeat", action="store_true", help="use sixteen copies of the input")
    parser.add_argument("--phase", type=int, default=1, choices=(0, 1))
    parser.add_argument("--flag", type=int, default=1, choices=(0, 1))
    parser.add_argument("--pair", type=int, default=1, choices=range(4))
    parser.add_argument("--edit", type=int, nargs=2, metavar=("TICK", "RAY"))
    parser.add_argument("--alarm", action="store_true", help="mount the large fixed detector")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    bits = args.bits*(16 if args.repeat else 1)
    out = observe(bits, args.phase, State(args.flag, args.pair),
                  edit=args.edit, alarm=args.alarm, backend=args.backend)
    print(out)
    if args.edit is not None:
        return
    k = bits.count("1")
    lag, e = divmod((k+1)//2+args.phase, 2)
    expected = State(args.flag, args.pair)
    if out.lag != lag:
        raise SystemExit("wrong incoming delay")
    for stored in out.rounds:
        if stored != expected:
            raise SystemExit("wrong loop update")
        expected = State(1-stored.flag, (stored.pair+1-2*stored.flag)%4)
    if lag % 4 == 0:
        h, p = out.rounds[-1]
        key, end = (("C", p+2+2*h) if e else
                    ("B", 1-p+2*h) if k % 2 else ("A", p+3+2*h))
        if (out.mode, out.terminal[44]) != (key, (1-h, end%4)):
            raise SystemExit("incorrect branch arithmetic")
    if args.alarm and out.hits != (() if k else (out.alarm_date,)):
        raise SystemExit("unexpected detector trace")


if __name__ == "__main__":
    main()
