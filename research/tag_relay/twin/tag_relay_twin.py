"""Two fixed sensor words on a single QueueVeto trajectory."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_six.hidden_tile_holly_six import SENSOR, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PIN, compile_turn
from research.general.orbits.orbits import sample
from research.tag_relay.head.tag_relay_head import _expand
from research.tag_relay.head_stream.tag_relay_head_stream import LENGTH, START, WIDTH, _run
from research.tag_relay.veto.tag_relay_veto import PERIOD, contact, program, source
from research.tag_relay.veto_fixed.tag_relay_veto_fixed import DELAY, _face, date, parse


@lru_cache(maxsize=2)
def report(empty):
    """The two 792-opcode payloads including contact and post-map."""
    text = (REPO_ROOT/"Rule30"/"TagRelayTwin.lean").read_text()
    codes = re.findall(r'"([012]+)"', text)
    if len(codes) != 2:
        raise AssertionError("missing post-map certificate")
    return compile_turn(32 if empty else 8)[:-189]+_expand(codes[not empty], 189)


@lru_cache(maxsize=4)
def pattern(empty, backend="auto"):
    panels, _, samples = _run((report(empty),), 4, backend)
    return panels[0], samples[-LENGTH:]


def cards(r, s, extra):
    """The same western program for all four independent bit assignments."""
    if extra < 0:
        raise ValueError("negative extension")
    turns = list(program(r, s, extra+12))
    for i in range(12+extra):
        if i % 5 < 2:
            turns[i-12-extra] = report(i % 5 == 1)
    # A common release card resets all inputs to labels below 4.
    return tuple(turns)+(contact(0),)


def board(tape, extra=0, *, full=True, backend="auto"):
    r, s, bits = parse(tape)
    return _face(cards(r, s, extra), bits, backend, full)


@dataclass(frozen=True)
class Trace:
    heads: str
    registers: tuple[int, ...]
    marked: tuple[int, ...]
    empty: tuple[int, ...]
    column: str


def replay(tape, extra=0, *, flip=None, full=False, backend="auto"):
    """Scan all starts in a raw physical column. Flip after the selected read."""
    r, s, bits = parse(tape)
    count = len(tape)+17+extra
    if flip is not None and flip not in range(count):
        raise ValueError("out-of-range flip")
    tapes, alerts = source(bits, r, s, extra+12, flip=flip)
    row = board(tape, extra, full=full, backend=backend)
    stop = date(count+1)+LENGTH+202
    windows = [(t, SENSOR, 1) for t in range(stop)]
    for k in range(count+2):
        windows.extend(((DELAY+PERIOD*k, 0, 11), (date(k), START, WIDTH)))
        if k < count:
            windows.append((DELAY+PERIOD*k+ADMIT, PIN, 1))
    windows.sort(key=lambda w: w[0])
    edit = None if flip is None else (DELAY+PERIOD*flip+ADMIT, PIN)
    _, samples = sample(row, windows, backend, flip=edit)
    column = "".join(v for w, v in zip(windows, samples) if w[1] == SENSOR)
    rest = [(w, v) for w, v in zip(windows, samples) if w[1] != SENSOR]
    heads = "".join(v for w, v in rest if w[1] == PIN)
    if heads != "".join((t+"0")[0] for t in tapes[:count]):
        raise AssertionError(("head mismatch", heads, tapes))
    labels = []
    for w, cells in rest:
        if w[1] == 0:
            i = int(cells[4]+cells[6:8], 2)
            if not cells.startswith(packet(i)):
                raise AssertionError(("register", len(labels), cells))
            labels.append(i)
    if labels[-1] >= 4:
        raise AssertionError("release did not reset the register")
    result = []
    for empty in (False, True):
        panel, word = pattern(empty, backend)
        expected = tuple(date(k) for k in range(len(tape)+5+int(empty), count, 5)
                         if (not tapes[k] if empty else alerts[k]))
        physical = tuple(w[0] for w, body in rest if w[1] == START and body == panel)
        observed = tuple(positions(column, word))
        if physical != expected or observed != expected:
            raise AssertionError(("alarm disagreement", empty, physical, observed, expected))
        result.append(observed)
    return Trace(heads, tuple(labels), *result, column)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape", help="uncompressed initial tape")
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--flip", type=int)
    p.add_argument("--full", action="store_true")
    args = p.parse_args()
    result = replay(args.tape, args.extra, flip=args.flip, full=args.full)
    print("heads", result.heads)
    print("marked", result.marked)
    print("empty", result.empty)
