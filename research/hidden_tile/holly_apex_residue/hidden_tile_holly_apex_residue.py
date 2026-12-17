"""A fixed stationary release for two arbitrarily long Bobbin input words."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_sextet_pin.hidden_tile_holly_apex_sextet_pin import FACE, PAIRS
from research.hidden_tile.holly_home.hidden_tile_holly_home import load as load_four, preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, START, starts
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES
from research.tag_relay_apex.bridge import tag_relay_apex_bridge as bridge
from research.tag_relay_apex.launch.tag_relay_apex_launch import load as launch
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import Command, command, offset
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import assemble, timing

KEEP = ("S"*4+"A"+"S"*4+"D"+"S"*12+"C"+"S"*13+"A"+"S"*2+"D"+"S"*2+"A"+"S"*9+"AC"+"S"*11,)
SHIFT = ("S"+"DA"+"S"*19+"C"+"S"*13+"A"+"S"*2+"D"+"S"*2+"A"+"S"*9+"AC"+"S"*11,)
SPLIT = ("S"*37+"A"+"S"*2+"D"+"S"*6+"D"+"S"*3+"A"+"S"*14+"D"+"S"*8+"CD"+"S"*4,)
TABLE = ("01110", "10100", "10000", "11111", "01000")
PULSES = (431285,)*3+(406481,)+(431285,)*20+(361516,)+(431285,)*10+(508087,)


def source(u, v):
    """The input substitution alone. Each letter supplies five or six records."""
    def letters(s):
        return "".join("010000" if b == "1" else "00000" for b in binary(s))
    return load(letters(u)+"000100"+letters(v)+"0000")


def terminal_tape(y, backend):
    """All sixteen incoming labels receive this same control."""
    z = preload(bridge.leave(y, backend), 126, PAIRS, backend)+word(FACE, 191)
    z = load_four((431285,)*256+PULSES, z, backend)
    tail = preload(bridge.enter(z, backend), bridge.TICKS, bridge.clock(), backend)
    n = 3216
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    start = preload(tail+word(bridge.FACE, bridge.WIDTH)[:-2], date, rim, backend)
    return launch(start+bridge.panel(n), backend)


def terminal_state(i):
    return bridge.LIFT[4 if 52483 >> i & 1 else 12]


TERMINAL = Command(40106, terminal_tape, terminal_state)


def program(u, v):
    def letters(s):
        return tuple(SHIFT if b == "1" else KEEP for b in binary(s))
    return letters(u)+(SPLIT,)+letters(v)+(TERMINAL,)


def phases(ops):
    labels = [5]
    for op in ops:
        labels.append(command(op).state(labels[-1]))
    return tuple(labels)


def detect(column):
    """Search every complete window without using the two words or their lengths."""
    return tuple(t for t in starts(column)
                 if t+38117 < len(column) and all(column[t+j] == "1" for j in PROBES[:42])
                 and "1" in column[t+38111:t+38118])


def board(ops, backend="auto"):
    """Compute only the exact causal suffix through the last tested sample."""
    spins, landing = timing(ops, 1)
    end = landing-offset(spins)+40226
    data = assemble(ops, spins, end-SITE-landing+1, backend)
    if len(data) != end-SITE:
        raise AssertionError("incomplete causal suffix")
    return Row(data+word(PHASES[5], 38), -len(data)), end


@dataclass(frozen=True)
class Replay:
    engine: str
    phases: tuple
    pin_time: int
    pin: int
    candidates: int
    hits: tuple


def replay(u, v, backend="auto", *, toggle=False):
    """One ordinary orbit. The optional intervention flips only the live pin."""
    ops = program(u, v)
    row, end = board(ops, backend)
    t = 0
    windows = [(time, SITE, 1) for time in range(end+1)]
    labels = phases(ops)
    packets = {}
    for op, label in zip(ops, labels[:-1], strict=True):
        packets[t, 0] = word(PHASES[label], WIDTHS[label])
        t += command(op).cost
    pin = t-569
    windows.append((pin, 235, 11))
    windows.extend((time, j, len(s)) for (time, j), s in packets.items())
    windows.sort()
    engine, seen = sample(row, windows, backend, flip=(pin, 245) if toggle else None)
    column = []
    bit = None
    for (time, j, _), value in zip(windows, seen, strict=True):
        if j == SITE:
            column.append(value)
        elif j == 235:
            if value[:10] != word(493, 10):
                raise AssertionError("receiver context")
            bit = int(value[10])
        elif packets[time, j] != value:
            raise AssertionError(("station", time, j, value))
    if bit != int(labels[-1] == 5):
        raise AssertionError("logical and physical pin disagree")
    column = "".join(column)
    hits = detect(column)
    if hits != ((t+START,) if bit ^ toggle else ()):
        raise AssertionError(("unexpected release", hits))
    return Replay(engine, labels if not toggle else labels[:-1], pin, bit, len(starts(column)), hits)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("u")
    cli.add_argument("v")
    cli.add_argument("--toggle", action="store_true", help="diagnostic flip of the decision cell")
    args = cli.parse_args()
    print(replay(args.u, args.v, toggle=args.toggle))
