"""Replay one-cell NAND returns, quota selection and the stationary zero test."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PLUS, PULSE, _Compiler
from research.bobbin.relay.bobbin_relay_rail_twin_stage import _prepare
from research.general.grid_revisit.grid_revisit_clock_rail_counter import cap
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row

# Phase 5 (low) and phase 1 (high). The last two columns both mean set.
CODES = ((0x7C4E823DC, 0x7C4E8B92B, 0x7C4E8BBBA),
         (0x7C4660EAC, 0x7C466952D, 0x7C466978B))
WIDEN = (0x1FFD98AF18BA7295311F7A1C106C264984C5E, 147,
         "021221020212210202122102021221020212210202122102021210002020002212120222121212120")
READ = (0xB374C61D994817402DEE1829644351A31481DBE0245197ADD, 197,
        "021221020212210202122102021221020212210202122102021221020212210202122102"
        "0212210202122102021221020212100202020212122121212121212020212121")
NARROW = (0, 3, "2102210222121221210")
KEEP = (0x6DEDE, 19, PULSE[:4])
WORD = "01101101"


def check_bit(a):
    if a not in (0, 1):
        raise ValueError("expected a bit")


def patch(c):
    check_bit(c)
    return 0xF676 + 8*int(c)


def hold(a, m, c):
    """Start at the write cut. Beyond the pin patch the stock is period four."""
    check_bit(a)
    if m not in range(3):
        raise ValueError("expected marker 0, 1 or 2")
    data = f"{patch(c):016b}{CODES[a][m]:035b}00"
    return Row(data, 1-len(data), "0111")


def stored(a, m, c, laps, backend="auto"):
    if laps < 0:
        raise ValueError("negative lap count")
    windows = [(80+16*j, -92-8*j, 35) for j in range(laps+1)]
    engine, raw = sample(hold(a, m, c), windows, backend)
    return engine, tuple(int(w, 2) for w in raw)


@dataclass(frozen=True)
class Choice:
    enable: int
    high: int
    low: int

    def __post_init__(self):
        check_bit(self.enable)
        if min(self.high, self.low) < 0:
            raise ValueError("negative quota")

    @property
    def size(self):
        return self.high+self.low

    @property
    def ticks(self):
        return 195+495*self.size

    @property
    def width(self):
        return 327+713*self.size


def _write(c, enable):
    c.append((int("E"*30, 16) << 16)+patch(enable), 136, "02122102"*10)


def recovered(a, m, c, backend="auto"):
    """The 35-to-35 route clears the marker and keeps the complemented bit."""
    initial = hold(a, m, c)
    compiler = _Compiler()
    _write(compiler, c)
    compiler.append(*READ)
    data = f"{compiler.word:0333b}"+initial.data[-37:]
    row = Row(data, 1-len(data))
    engine, raw = sample(row, [(80, -92, 35), (216, -153, 35)], backend)
    return engine, tuple(int(w, 2) for w in raw)


def _nand(c, enable):
    c.append(*WIDEN)
    _write(c, enable)
    c.append(*NARROW)


def _block(c, choice):
    _nand(c, choice.enable)
    c.append(0, 22, "0"*11)
    c.append(*KEEP)
    for word, k in ((MINUS, choice.high), (PLUS, choice.low)):
        for _ in range(k):
            c.append(word, 713, PULSE*33)


def _row(a, word, width, period="0"):
    check_bit(a)
    # Ray 2 contains the sole independent input bit.
    bits = f"{word:0{width}b}" if width else ""
    return Row(bits+str(int(a))+"00", -width-2, period)


def bare(a, controls):
    """Finite prefix of the continuous loop. Unused farther rays are blank."""
    c = _Compiler()
    for v in controls:
        _nand(c, v)
    return _row(a, c.word, c.width)


@dataclass(frozen=True)
class Machine:
    row: Row
    commands: tuple[Choice, ...]
    tick: int
    ray: int


@lru_cache(maxsize=16)
def _prepare_program(commands):
    """No running count, branch result or launch bit enters this compiler."""
    c = _Compiler()
    for q in commands:
        _block(c, q)
    c.append(*KEEP)
    t, n = c.depth, 3+c.width
    if t % 15 != 4:
        raise AssertionError("misaligned terminal phase")
    # Complete the finite correction out to the uniform Sync.recover bound.
    for _ in range((t+119)//120):
        c.append(MINUS, 713, "")
    period = f"{_prepare(PULSE[:4], MINUS, 713):0713b}"[::-1]
    return c.word, c.width, period, t, n


def install(a, commands):
    seq = tuple(commands)
    bits, width, period, t, n = _prepare_program(seq)
    return Machine(_row(a, bits, width, period), seq, t, n)


@dataclass(frozen=True)
class Reading:
    incoming: int
    phase_word: int
    pin: int
    marker_word: int
    outgoing: int
    amount: int | None


def _probe(t, n, width=1):
    return t, t-n-width+1, width


def _readings(row, schedule, final, flip, backend):
    """All cuts come from dimensions alone, including the count bounds."""
    groups, probes = [], set(final)
    t, n = 0, 2
    for dt, dn, bound in schedule:
        head = (_probe(t, n), _probe(t+81, n+113, 35), _probe(t+81, n+151),
                _probe(t+161, n+249, 35), _probe(t+180, n+286))
        t += dt
        n += dn
        tail = tuple(_probe(t+15*r, n) for r in range(bound+1))
        groups.append((head, tail))
        probes.update(head+tail)
    if flip is not None and flip not in range(len(groups)):
        raise ValueError("invalid pin index")
    edit = None if flip is None else groups[flip][0][2][:2]
    probes = sorted(probes)
    engine, raw = sample(row, probes, backend, flip=edit)
    data = dict(zip(probes, raw, strict=True))
    readings = []
    for head, tail in groups:
        k = "".join(data[q] for q in tail).index("0") if tail else None
        readings.append(Reading(*(int(data[q], 2) for q in head), k))
    return engine, tuple(readings), "".join(data[q] for q in final)


def gates(a, controls, backend="auto", *, flip=None):
    controls = tuple(controls)
    k = len(controls)
    return _readings(bare(a, controls), [(180, 286, -1)]*k,
                     [_probe(180*k, 2+286*k)], flip, backend)


def replay(machine, visits=1, backend="auto", *, flip=None):
    """After the final branch, read the expanding counter through its first zero."""
    if visits < 1:
        raise ValueError("expected at least one visit")
    schedule = [(q.ticks, q.width, max(q.high, q.low)) for q in machine.commands]
    final = [_probe(machine.tick+495*visits+15*r, machine.ray+713*visits-1)
             for r in range(visits+1)]
    engine, readings, last = _readings(machine.row, schedule, final, flip, backend)
    return engine, readings, last.index("0")


def closed(machine):
    """A different terminal row with a fixed local all-time zero test."""
    d = machine
    threshold = 33*((d.tick+119)//120)+44
    end = d.tick+510*threshold+17588
    gap = (d.row.left[::-1]*(threshold+36))[1:]
    row = Row(cap(end)+gap+d.row.data, -1160-4*end, "01")
    return row, end


def alarm(machine, backend="auto"):
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast to scan the alarm")
    row, end = closed(machine)
    engine, hit = first(row, WORD, end+232, backend, site=-6, vertical=True)
    return engine, None if hit is None else hit-7, end+232


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("initial", type=int, choices=(0, 1))
    cli.add_argument("commands", nargs="*", help="enable,high,low")
    cli.add_argument("--visits", type=int, default=3)
    cli.add_argument("--flip", type=int, help="diagnostic pin flip after sampling round j")
    cli.add_argument("--alarm", action="store_true", help="use the stationary end instead")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    commands = [Choice(*map(int, s.split(","))) for s in args.commands]
    m = install(args.initial, commands)
    if args.alarm:
        if args.flip is not None:
            cli.error("the alarm replay uses an unedited row")
        engine, hit, through = alarm(m, args.backend)
        print(engine, WORD, "at site -6, first start", hit, "observed through", through)
        return
    engine, readings, count = replay(m, args.visits, args.backend, flip=args.flip)
    print(engine, "quota results", [r.amount for r in readings], "later count", count)


if __name__ == "__main__":
    main()
