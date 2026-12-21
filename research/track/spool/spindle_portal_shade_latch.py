"""Two live Rule 30 bits with an arbitrary four-state update per 47 ticks.

The data selects the initial count. The initial patch for every
command is prepared without needing any intermediate machine value.
"""

from argparse import ArgumentParser
from collections import defaultdict
from copy import copy
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade import CLOCK, PLATE
from research.track.spool.spindle_portal_shade_binary import record


@dataclass(frozen=True)
class Command:
    width: int
    word: int
    trace: str
    action: str


# The table lists f(0), ..., f(3), where state x+2y occupies the
# two outer cells of x011y in increasing ray order (east to west).
PARTS = (
    Command(34, 0x187F200CF, "121222021202021201212120", "1302"),
    Command(6, 0x2E, "2120", "1023"),
    Command(10, 0x36, "002020", "1123"),
    Command(10, 0x17C, "1212120", "0123"),
    Command(12, 0x396, "02122012", "0132"),
    Command(10, 0x37C, "2020212", "2301"),
    Command(20, 0x9A0CF, "22021212220212", "0130"),
    Command(20, 0x60272, "12121212020212", "2033"),
    Command(6, 0xE, "0212", "3201"),
    Command(20, 0x52F4E, "12121220200212", "0003"),
)

SUM = 0xA5EFECD9B944FEAEB2A8BE
TRACE = "020202122002122202121212002020200121212121212120021221202001212020202020012200212"
DOCK = ((0xF97C8, "0121222021212220"), (0xE8278, "0121212122020212"))


def index(table):
    if len(table) != 4 or set(table)-set("0123"):
        raise ValueError("specify four output states, each from 0 through 3")
    return int(table[::-1], 4)


@lru_cache(maxsize=1)
def compile_all():
    """Reproduce the Lean lookup table by exact-duration dynamic programming."""
    next_codes = tuple(tuple(sum(int(p.action[(c >> 2*j) & 3]) << (2*j) for j in range(4))
                             for c in range(256)) for p in PARTS)
    paths = defaultdict(lambda: defaultdict(dict))
    paths[0][0][index("0123")] = ()
    for t in range(48):
        for width, options in paths.pop(t, {}).items():
            if t == 47 and width == 68 and len(options) == 256:
                return tuple(options[i] for i in range(256))
            for k, p in enumerate(PARTS):
                if t+len(p.trace) > 47 or width+p.width > 68:
                    continue
                target = paths[t+len(p.trace)][width+p.width]
                for c, commands in options.items():
                    target.setdefault(next_codes[k][c], commands+(k,))
    raise AssertionError("incomplete synchronized instruction set")


def rom():
    """Sixteen chunks in the order used by Latch.rowCode."""
    slots = compile_all()
    for r in range(16):
        yield sum((k+1) << (32*i+4*j) for i in range(16)
                  for j, k in enumerate(slots[16*r+i]))


@lru_cache(maxsize=12)
def _header(m, swap):
    # All binary records have the same inverse carry. The western
    # preparation therefore sees their length, never their contents.
    c = _Compiler()
    c.append(0, 0, PULSE*(33*m)+PULSE[:4])
    c.append(PLATE[0], 89, CLOCK[::-1]*4)
    c.append(SUM, 90, TRACE[::-1])
    bits, edge = DOCK[swap]
    c.append(bits, 23, edge[::-1])
    return c


@lru_cache(maxsize=32)
def _hardware(m, swap, code):
    c = copy(_header(m, swap))
    slots = compile_all()
    for f in code:
        for k in slots[index(f)]:
            p = PARTS[k]
            c.append(p.word, p.width, p.trace[::-1])
    assert (c.width, c.depth) == (202+68*len(code), 161+495*m+47*len(code))
    return f"{c.word:0{c.width}b}"


def install(data, code, swap=False):
    if set(data)-set("01") or swap not in (0, 1):
        raise ValueError("expected binary input and a Boolean layout selector")
    tail = _hardware(len(data), swap, tuple(code))
    bits = tail+"".join(record(b) for b in reversed(data))+f"{KEEP:019b}000"
    return Row(bits, 1-len(bits), "0", "0")


def position(m, j):
    """Time and absolute site of the eastern (low) register cell."""
    t = 161+495*m+47*j
    return t, t-(219+713*m+68*j)


def replay(data, code, swap=False, *, flip=None, backend="auto"):
    """Return raw sum and register windows. Optional (stage, 0/1) diagnostic edit."""
    code = tuple(code)
    row = install(data, code, swap)
    m = len(data)
    t = 145+495*m
    probes = [(t, t-(200+713*m), 2)]
    for j in range(len(code)+1):
        t, x = position(m, j)
        probes.append((t, x-4, 5))
    edit = None
    if flip is not None:
        j, high = flip
        if not 0 <= j < len(code) or high not in (0, 1):
            raise ValueError("expected an input stage and register bit 0 or 1")
        t, x = position(m, j)
        edit = (t, x-4*high)
    engine, raw = sample(row, probes, backend, flip=edit)
    return engine, raw[0], tuple(raw[1:])


def state(window):
    if len(window) != 5 or window[1:4] != "110":
        raise ValueError("invalid register frame")
    return int(window[4])+2*int(window[0])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("maps", nargs="*")
    p.add_argument("--swap", action="store_true")
    p.add_argument("--flip", type=int, nargs=2, metavar=("STAGE", "BIT"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, pair, windows = replay(args.data, args.maps, args.swap,
                                   flip=args.flip, backend=args.backend)
    print(engine, "initial sum cells (carry, complemented digit)", pair)
    for j, w in enumerate(windows):
        print("stage", j, "low bit at", position(len(args.data), j),
              "west to east", w, "state", state(w))


if __name__ == "__main__":
    main()
