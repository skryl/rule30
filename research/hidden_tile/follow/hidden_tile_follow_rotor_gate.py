"""Trigger the cycling register from two independent input masks."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import binary
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge import install as converter
from research.hidden_tile.follow.hidden_tile_follow_path import WORDS, plate
from research.hidden_tile.follow.hidden_tile_follow_rotor import tails


SITE = -1741
LINK = (0,)*7+(1, 0)


def install(f, g):
    if len(binary(f)) != len(binary(g)):
        raise ValueError("supply matching operand lengths")
    west = "".join(plate(b, (22+13*k) % 34) for k, b in reversed(list(enumerate(LINK))))
    return converter(("0"*8).join(f), ("0"*8).join(g), site=7890, western=west, left=tails()[0])


def alarm(x, through, backend="auto", flips=()):
    hits = []
    for word in WORDS:
        engine, t = first(x, word, through, backend, site=SITE, flips=flips)
        if t is not None:
            hits.append((t, word[0]))
            through = t
    return engine, min(hits, default=None)


@dataclass(frozen=True)
class Reply:
    engine: str
    hit: tuple[int, str] | None = None
    contact: int | None = None
    pins: tuple[str, ...] = ()
    trials: tuple[tuple[int, int, str, int, str], ...] = ()


def replay(f, g, *, backend="auto", diagnostic=False):
    """Only after the detector fires, locate the gate for additional measurements."""
    x = install(f, g)
    engine, hit = alarm(x, 31172+11940*max(0, len(f)-1), backend)
    if not hit:
        return Reply(engine)
    k, off = divmod(hit[0]-31172, 11940)
    if off != 0 or k < 0 or k >= len(f):
        raise AssertionError(f"unexpected contact at {hit[0]}")
    t = 6432+3060*k
    windows = [(t+r, t+r+345, 4) for r in range(5)]
    _, pins = sample(x, windows, engine)
    rows = []
    if diagnostic:
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
            edits = []
            if int(pins[0][0]) != a:
                edits.append((t, t+345))
            if int(pins[3][1]) != b:
                edits.append((t+3, t+349))
            _, (v,) = sample(x, [windows[-1]], engine, flips=edits)
            _, changed = alarm(x, hit[0], engine, flips=edits)
            if changed is None:
                raise AssertionError("no marker after diagnostic")
            rows.append((a, b, v[0], *changed))
    return Reply(engine, hit, t, tuple(pins), tuple(rows))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("f")
    p.add_argument("g")
    p.add_argument("--diagnostic", action="store_true")
    args = p.parse_args()
    print(replay(args.f, args.g, diagnostic=args.diagnostic))
