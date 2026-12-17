"""Listen to every pop of the moving Queue, including internal scans.

The speaker is still the external first-return reader. The separate
listener sees only the ordered data-tap bits or the pop-empty flags.
The CLI replays the annotated source on the small eight-rule latch.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, encode as install, header
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import binary

CODES = {"1": "0", "0": "10", None: "11"}


class Listener:
    """Fixed window, with no initial phase, command count or time input."""

    def __init__(self, *, raw=True):
        self.width = 29 if raw else 15
        self.mask = (3 | (3 << 27)) if raw else (1 | (1 << 14))
        self.history = 0

    def feed(self, bit):
        if bit not in ("0", "1"):
            raise ValueError("expected a single binary sample")
        self.history = ((self.history << 1) | int(bit)) & ((1 << self.width)-1)
        return self.history & self.mask == self.mask


def reports(bits, *, raw=True):
    """Return window starts. The report arrives at the last bit of each window."""
    listener = Listener(raw=raw)
    for i, b in enumerate(binary(bits)):
        if listener.feed(b):
            yield i+1-listener.width


@dataclass(frozen=True)
class Samples:
    flags: str
    raw: str


def source(program, tape, commands):
    """Trace all pop answers on the ordinary cyclic tag source."""
    flags, raw = [], []
    for j, (p, w) in enumerate(program.states(tape, commands)):
        if j == commands or not w:
            break
        writing = w[0] == "1" and bool(program.rules[p])
        answers = w if writing else w[0]
        for b in answers:
            flags.append("0")
            raw.append(CODES[b])
        if writing:
            flags.append("1")
            raw.append(CODES[None])
    return Samples("".join(flags), "".join(raw))


def moving(program, tape, commands, backend="python"):
    """Small-board check using the actual raw data cells and the unedited orbit.

    Every sampled window is verified independently against the Rule 30 run.
    Intended for tiny headers and few commands, because first returns grow fast.
    """
    row = install(program, tape, backend)
    reader = Observer(row, len(program.rules), len(header(program)))
    flags, raw = [], []
    for _ in range(commands):
        board = reader.board()
        event = reader.observe()
        if event.halted:
            break
        for pop in (event.head, *event.search):
            first = reader.ray(board, pop.first, pop.address+1)
            raw.append(first)
            if first == "1":
                raw.append(reader.ray(board, pop.end, pop.address+2))
            flags.append("1" if pop.bit is None else "0")
    reader.verify(backend)
    return Samples("".join(flags), "".join(raw))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--commands", type=int, default=400)
    parser.add_argument("--payload", default="010")
    parser.add_argument("words", nargs="*", default=("0", "00000", "00100"))
    args = parser.parse_args()
    table = latch(args.payload).program
    for word in args.words:
        if not word:
            parser.error("expected nonempty latch inputs")
        data = source(table, encode(word), args.commands)
        print(f"{word}, {data.flags.count('1')} internal empty tests")
        print("empty-flag windows", list(reports(data.flags, raw=False)))
        print("raw-tap windows", list(reports(data.raw)))
