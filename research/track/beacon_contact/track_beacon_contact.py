"""Literal Script frame positions and an autonomous Rule 30 comparison."""
from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run

from research.double_relay.bobbin_script_deck.double_relay_bobbin_script_deck import Layout, rows
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, MARKER, PIN, WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1)
def frames():
    """Read the indicated raw command bits directly from the program."""
    layout = Layout(rows())

    def bit(place, q):
        i, phase = divmod(q, 8)
        inside = place <= i < place+layout.N
        return str(int(phase == (layout.bit(i-place) if inside else 0)))

    return {s: bit(p, 57)+bit(p, 80) for s, p in zip(".XY", (4, 7, 10))}


def select(slots):
    if set(slots)-set(".XY"):
        raise ValueError("use X, Y or .")
    return "".join(frames()[c] for c in slots)


@lru_cache(maxsize=5)
def inverse(ticks):
    if not PIN.is_file():
        raise RuntimeError("build the existing hidden_tile_pin executable")
    clock = "".join(str(x >> 24) for x in CLOCK)
    p = run([PIN, "--load"], input=f"{ticks} {clock} 101010101\n", text=True,
            capture_output=True, check=True).stdout.strip()
    if len(p) != 3*ticks+9:
        raise AssertionError("short stripe")
    return p[1:]


def install(bits):
    n = len(bits)
    k = n//2
    reserve = 72*n+2*k+18
    t = 54+714*n+17*k+68*reserve
    delay = WORDS[0][-2:]+WORDS[0]*(3*reserve)
    data = "".join(BLOCKS[int(b)][:828] for b in reversed(bits))
    row = Row(inverse(t)+delay+data+HEADER, -4*t-8, "10", WORDS[0])
    return row, t, row.start+len(row.data)-234


def experiment(slots, edit=None):
    bits = select(slots)
    row, t, launch = install(bits)
    probes = []
    for i in range(len(bits)):
        tick = 683+714*i+17*bits[:i].count("1")
        probes.append((tick, launch-828*i-705+tick, 1))
    if edit is not None and (not 0 <= edit < len(bits) or bits[edit] != "1"):
        raise ValueError("choose a selected high")
    flip = probes[edit][:2] if edit is not None else None
    windows = sorted(probes+[(j, -10, 22) for j in range(t+1)])
    _, values = sample(row, windows, flip=flip)
    contacts = ""
    hits = []
    for (j, _, width), value in zip(windows, values, strict=True):
        if width == 1:
            contacts += value
        elif MARKER in value:
            hits.append((j, value.index(MARKER)-10))
    return t, contacts, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("slots", help="X, Y and neutral . slots in first-bank order")
    parser.add_argument("--edit", type=int, help="clear this reached high in a diagnostic run")
    args = parser.parse_args()
    t, contacts, hits = experiment(args.slots, args.edit)
    print("bits", select(args.slots), "observed crossing cells", contacts)
    print("through", t, "first ten hits (tick, site)", hits[:10])
