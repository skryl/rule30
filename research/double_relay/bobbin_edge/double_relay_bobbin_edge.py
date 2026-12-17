"""Read Eight decisions and returns from individual head samples.

The finite reader has no phase, command number, seed or predicted dates.
The included source driver supplies exactly one head bit per command.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.double_relay.bobbin_eight.double_relay_bobbin_eight import GROW, P


@dataclass(slots=True)
class Reader:
    window: int = 0
    saved: int | None = None

    def push(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one bit")
        v = self.window = ((self.window << 1) | bit) & ((1 << 18) - 1)
        if (v & 1) and (v & 6):              # high at distance one or two
            self.saved = (v >> 2) & 1
        elif (v & 1023) == 513:              # 1, eight zeros, 1
            b, self.saved = self.saved, None
            if b is not None:
                return b, (v >> (17 if b else 1)) & 1
        return None


class Record(NamedTuple):
    command: int
    sent: int
    returned: int


def observe(samples):
    """Timestamps are attached outside the reader, solely for display."""
    reader = Reader()
    for t, bit in enumerate(samples):
        pair = reader.push(bit)
        if pair is not None:
            yield Record(t, *pair)


def heads(n, count):
    if n < 1 or count < 0:
        raise ValueError("need a positive seed and nonnegative stream length")
    if count:
        for _, w in GROW.program.states(P*n, count-1):
            yield int(w[0])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("seed", nargs="?", type=int, default=1)
    p.add_argument("--commands", type=int, default=1400)
    args = p.parse_args()
    print("command sent returned")
    for record in observe(heads(args.seed, args.commands)):
        print(*record)


if __name__ == "__main__":
    main()
