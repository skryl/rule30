"""Load both counters from finite binary fields on the fixed Boot table."""
from argparse import ArgumentParser

from research.double_relay.bobbin_script_deck.double_relay_bobbin_script_deck import PROGRAM as SCRIPT
from research.double_relay.bobbin_script_deck.double_relay_bobbin_script_deck import initial, rows, run, tape
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


# The only change to labels 0..17 is the rewind target. The 21 new labels
# are numbered as in Rule30.DoubleRelayBobbinScriptBootCode.
PROGRAM = SCRIPT[:16]+(
    ("rewind", 34), ("halt",),
    ("read", 20, 19), ("read", 21, 32),   # test X,Y
    ("read", 26, 22), ("read", 27, 23),   # read digit
    ("dec", 1, 24, 28), ("dec", 2, 25, 29),
    ("inc", 3, 26), ("inc", 3, 27),
    ("inc", 3, 22), ("inc", 3, 23),
    ("dec", 3, 30, 18), ("dec", 3, 31, 19),
    ("inc", 1, 28), ("inc", 2, 29),
    ("read", 0, 33), ("inc", 3, 32),      # entry address
    ("read", 36, 35), ("read", 37, 38),   # skip X,Y on rewind
    ("read", 34, 34), ("read", 35, 35),
    ("read", 0, 38),                       # skip entry address
)


def field(n):
    if n < 0:
        raise ValueError("negative input")
    return tuple(b for i in reversed(range(n.bit_length())) for b in (1, (n >> i) & 1))+(0,)


def script(table, s):
    validate(table, s)
    return field(s.x)+field(s.y)+(0,)*s.pc+(1,)+tape(table)


def cells(table, s):
    """Exact number of initial controller letters, independent of run time."""
    return 7+2*len(script(table, s))


def ceiling(m, x, y):
    return 20+4*(max(0, x.bit_length()-1)+max(0, y.bit_length()-1))+4*m*m+12*m


def replay(table, s, limit):
    """Generate and evolve a raw packed word. All three registers start at 0."""
    layout = Layout(rows(PROGRAM))
    word = initial(layout, 18, (0, 0, 0), script(table, s))
    yield from run(layout, word, limit)


def instructions(table, s, limit):
    """Read a boundary only when the generated suffix is the full CM2 script."""
    suffix = tape(table)
    wanted = suffix+(0,)*(len(script(table, s))-len(suffix))
    for tick, result, snapshot in replay(table, s, limit):
        if snapshot is None:
            yield tick, result, None
        elif snapshot.pc == 0 and snapshot.marker == 12 and snapshot.script() == wanted:
            yield tick, result, snapshot.state()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--pc", type=int, default=0)
    parser.add_argument("--passes", type=int, default=64)
    args = parser.parse_args()
    start = State(args.pc, args.x, args.y)
    print("initial controller cells", cells(EXAMPLE, start))
    for tick, result, state in instructions(EXAMPLE, start, args.passes):
        print(tick, state or "empty", "sweeps", result.sweeps,
              "CTS commands", result.commands)
