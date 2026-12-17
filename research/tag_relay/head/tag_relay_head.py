"""One raw Rule 30 pin for every original and generated cyclic-tag digit."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import re

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN
from research.hidden_tile.holly_home.hidden_tile_holly_home import LAND, PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import TAPES
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, GATE, PIN, ROTATE, compile_turn
from research.tag_relay.stock.tag_relay_stock import assemble, observe


RULES = ("11", "01", "001", "", "", "001")
PAIRS = ((357870, 328479), (2502, 20840))
# On generated turns 0..7, a code names the entire current tape.
# The first digit, when present, is always the complemented high bit.
BOOKS = (
    ("11", "11001", "1101", "1101001", "", "001", "01", "01001"),
    ("1", "1001", "101", "101001", "", "01", None, None),
    ("1", None, None, None, "", "01", "001", "01001"),
    ("1", None, None, "1001", "", "01", "001", None),
    ("1", "11", None, None, "", "01", "00111", None),
    ("1", None, "101", None, "", "01", None, "0111"),
    ("1", None, "111", None, "", "001", None, "01001"),
    (None, "11", "1001", None, "", "01", None, None),
)


def seed(abc, free):
    """The uncompressed original tape. Each pair de gives one de0000 block."""
    if len(abc) != 3 or len(free) % 2 or set(abc+free)-{"0", "1"}:
        raise ValueError("expected a binary triple and zero or more binary pairs")
    return abc+"".join(free[i:i+2]+"0000" for i in range(0, len(free), 2))


def _keys(name):
    return re.findall(r'"([012]+)"', (REPO_ROOT/"Rule30"/
                                      ("TagRelayHead"+name+".lean")).read_text())


def _expand(digits, total):
    out = tuple(op for d in digits for op in COMMANDS[int(d)])
    pad = total-len(out)
    if pad < 0 or pad % 9:
        raise AssertionError("invalid key cost")
    return (SPIN,)*pad+out


@lru_cache(maxsize=2)
def old(d):
    """A literal head on an old digit, while preserving all the pending bits."""
    if d not in (0, 1):
        raise ValueError("expected a binary digit")
    lead, one, zero = _keys("Old")
    return (LAND+_expand(lead, 585)+(SPIN,)*10+PAIRS[d]+(SPIN,)*6
            + _expand((zero, one)[d], 189))


def mode(k):
    return k if k < 8 else (11, 11, 8, 9, 10, 8)[k % 6]


@lru_cache(maxsize=12)
def active(m):
    """Change only the 189 commands after the common 18-command crossing."""
    if m not in range(12):
        raise ValueError("invalid active mode")
    lead = compile_turn(ROTATE)[:len(LAND)+585]
    keys = _keys("Keys")
    if len(keys) != 12:
        raise AssertionError("missing transition certificate")
    return lead+GATE+_expand(keys[m], 189)


def commands(free, extra=0):
    """Compile a schedule without receiving any of the three decisions."""
    if extra < 0:
        raise ValueError("expected a nonnegative number of extra turns")
    older = seed("000", free)[3:]
    return ((compile_turn(ROTATE),)*3+tuple(old(int(d)) for d in older)
            + tuple(active(mode(k)) for k in range(13+extra)))


def board(abc, free="", extra=0, backend="auto", *, full=True):
    seed(abc, free)
    return assemble(commands(free, extra), int(abc, 2) ^ 4, backend, full=full)


def source(abc, free="", extra=0, *, flip=None):
    """Direct CTS interpretation. Updated words are never used in the encoder."""
    initial = seed(abc, free)
    if extra < 0:
        raise ValueError("negative extra turns")
    n = len(initial)+13+extra
    if flip is not None and not (flip in range(3) or
            (abc in ("001", "111") and flip in range(len(initial)+8, n, 3))):
        raise ValueError("choose an initial admission or a reached repeated 001")
    tapes = [initial]
    for k in range(n):
        w = tapes[-1]
        tapes.append(w[1:]+(RULES[k % 6] if w.startswith("1") ^ (k == flip) else ""))
    return tuple(tapes)


def replay(abc, free="", extra=0, *, flip=None, backend="auto", full=False):
    """Trace one cone. The optional diagnostic acts immediately after sampling."""
    initial = seed(abc, free)
    n = len(initial)+13+extra
    raw = board(abc, free, extra, backend, full=full)
    edit = None if flip is None else (PERIOD*flip+ADMIT, PIN)
    expected = source(abc, free, extra, flip=flip)
    out = observe(raw, n, tuple((k*PERIOD+ADMIT, PIN, 1) for k in range(n)), backend, flip=edit)
    if out.readings != tuple((w+"0")[0] for w in expected[:-1]):
        raise AssertionError(("not the actual head", out.readings, expected))
    bits = abc
    for k, i in enumerate(out.states):
        if k < len(initial):
            if i != int(bits, 2) ^ 4:
                raise AssertionError(("old material", k, bits, i))
            if k < 3:
                bits = bits[1:]+str(int(out.readings[k]) ^ (k == flip))
        else:
            j = k-len(initial)
            book = BOOKS[j] if j < 8 else TAPES
            if book[i] != expected[k]:
                raise AssertionError(("generated queue", k, book[i], expected[k]))
            if j == 0 and i != int(bits, 2) ^ 4:
                raise AssertionError("lost pending decision")
    if bool(out.alarms) != (not expected[-1]):
        raise AssertionError("terminal alarm")
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("abc", help="initial three digits")
    parser.add_argument("free", nargs="?", default="", help="old digits, in pairs de")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", type=int, help="suppress or force a single admission")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    out = replay(args.abc, args.free, args.extra, flip=args.flip, full=args.full)
    print("true heads at site", PIN, "".join(out.readings))
    print("registers", " ".join(f"{i ^ 4:03b}" for i in out.states))
    print("short marks", out.marks)
    print("terminal alarm", out.alarms)
