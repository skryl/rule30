"""Turn one isolated cell into a persistent stationary Rule 30 register."""

from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import borrow_toggle_write as write
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

CONTACT = 7
DELAY = 97
PATCH = 0x901912a96fe32f589da113fdbc8a6e0
# (clock length, effective pair history, card width, card)
CARDS = ((13, 0x3bb8eff, 16, 0x0901), (12, 0x3e033b, 16, 0xc583),
         (24, 0xcee0cee0cee0, 24, 0xf1aaa0), (24, 0xbbbbbbbbeeef, 24, 0x8d4db1),
         (24, 0xeeeeeeeeeeee, 24, 0x9faaaa))


@lru_cache(maxsize=8)
def launch(script):
    """Exact common finite tape through site 6. Append the data cell at 7."""
    data = write.install(script, 0).data
    for t, p, w, x in reversed(CARDS):
        clock = "".join(str((p >> (2*i)) & 3) for i in range(t))
        data = _inverse("1"+data, t, clock)[1:]+f"{x:0{w}b}"[::-1]
    west = data[:-1]
    if not west.endswith(f"{PATCH:0127b}"[::-1]):
        raise AssertionError("unexpected inlet")
    return Row(west, CONTACT-len(west), "10")


def install(script, b, *, right="0"):
    if b not in (0, 1):
        raise ValueError("contact must be binary")
    row = launch(script)
    return Row(row.data+str(int(b)), row.start, row.left, right)


@dataclass(frozen=True)
class Result:
    engine: str
    bit: int
    register: str
    reports: tuple[int, ...]
    plus: str
    minus: str


def replay(row, script, *, time=0, extra=0, flip=None, backend="auto"):
    """Observe absolute cells on a supplied row with contact at time ticks."""
    if time < 0 or extra < 0:
        raise ValueError("negative time")
    first = time+DELAY
    end = first+write.PERIOD*len(script)
    site = write.SITE
    windows = [(t, site, CONTACT-site+1) for t in range(end+extra+1)]
    engine, words = sample(row, windows, backend, flip=flip)

    def read(t, i):
        return "".join(w[i-site] for w in words[first+t:end:write.PERIOD])

    reg = write.toggle.REGISTER
    hits = tuple(t for t, word in enumerate(words) if word.startswith(write.WORD))
    return Result(engine, int(words[time][-1]), read(0, reg)+words[end][reg-site], hits,
                  read(128, -10), read(127, -11))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("script", help="H hold, F flip, 0 or 1 write, R read")
    cli.add_argument("bit", type=int, choices=(0, 1))
    cli.add_argument("--east", default="0")
    cli.add_argument("--extra", type=int, default=0)
    args = cli.parse_args()
    print(replay(install(args.script, args.bit, right=args.east), args.script, extra=args.extra))
