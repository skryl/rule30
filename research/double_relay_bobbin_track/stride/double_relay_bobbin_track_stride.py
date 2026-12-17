"""A fixed progression of raw three-bit tests for eight-rule Track.

Requests depend only on two lengths. This script does a separate raw
cyclic tag run and verifies the charge equation at whole sweep boundaries.
It does not generate a physical command clock on an autonomous orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.flare.track_coincide.flare_track_coincide import replay as observe


def date(length, width, k):
    """Command index, numbered from zero, of the first of three samples."""
    if min(length, width) < 1 or k < 0:
        raise ValueError("positive binary lengths and nonnegative request index required")
    return 40*width - 30 + 8*(length-1)*k


@dataclass(frozen=True)
class Result:
    first: int
    step: int
    digits: str
    empty: int | None
    charges: int
    sweeps: int


def check(payload, word, limit=1200):
    if any(c not in "01" for c in payload+word):
        raise ValueError("binary words required")
    n, m = len(word), len(payload)
    first = date(m, n, 0)
    step = 8*(m-1)
    source = replay(payload, word, limit)
    highs = set(source.highs)
    digits = []
    end = limit if source.empty is None else source.empty
    for j in range(first, end-20, step or limit+1):
        v = sum(1 << i for i in range(3) if j+10*i in highs)
        if v == 7 and source.empty is not None and j+30 != source.empty:
            raise AssertionError("wrong date")
        digits.append(str(v))
    actual = [i-20 for i in source.fired if (i-20)%8 == 2]
    expected = [first+step*i for i, v in enumerate(digits) if v == '7']
    if actual != expected:
        raise AssertionError(("off-schedule triple", actual, expected))

    # Independent accounting. Keep only sweeps completed in this replay.
    elapsed = phase = charges = sweeps = 0
    while word:
        v = phase * word.count("1")
        cost = 20*len(word) + step*v
        if elapsed+cost > end:
            break
        sweeps += 1
        elapsed += cost
        selected = word[phase::2]
        charges += v + 5*phase*selected.count("1")
        phase, word = (phase+len(word))%2, (
            selected.replace("1", payload) if phase else selected)
        if elapsed+20*(2*len(word)-phase) != 40*n+step*charges:
            raise AssertionError("sweep accounting")
    if source.empty is not None and (word or elapsed != end or end != 40*n+step*charges):
        raise AssertionError("wrong exhaustion time")
    return Result(first, step, "".join(digits), source.empty, charges, sweeps)


FRAMES = (5, 6, 8, 10, 11, 16, 18, 24)


def install(bit):
    if bit not in (0, 1):
        raise ValueError("one literal bit required")
    return 0xF161420D | (bit << 12)


def trial(word, shift=0, *, backend="auto"):
    """The two rows work for every dyadic padding with arbitrary filler."""
    q, r = divmod(len(word), 5)
    if r or not q or q & (q-1) or word[::q] not in ("00000", "00100"):
        raise ValueError("expected a padded five-record test")
    b = int(word[2*q])
    source = check("00001", word, 40*len(word)+225)
    raw = observe(install(b), 25 if b else 6, shift, backend=backend)
    reads = "".join(v for i, v in enumerate(raw.codes) if i in FRAMES)
    if reads != source.digits or any(int(v) & 1 for i, v in enumerate(raw.codes) if i not in FRAMES):
        raise AssertionError("command heads or spacer mismatch")
    return source, raw


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("payload", nargs="?", default="00001")
    p.add_argument("word", nargs="?", default="00100")
    p.add_argument("--commands", type=int, default=1200)
    p.add_argument("--trial", action="store_true", help="replay a physical 00001 test")
    args = p.parse_args()
    if args.trial and args.payload != '00001':
        p.error('--trial is only for payload 00001')
    print(trial(args.word) if args.trial else check(args.payload, args.word, args.commands))
