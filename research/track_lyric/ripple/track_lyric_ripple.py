"""Relay timing checks for TrackLyricWestProbeTapsPipeCM.

One small synthetic line updates every cell each tick. A separate
eight-phase check skips transparent wires and derives the input ages
from reference queue states. Both are tests of the auxiliary timer.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_probe import Book
from research.track_lyric.sync.track_lyric_sync import alert, stride
from research.track.signal.track_signal import encode, table


BEGIN = (0, 0, 0, False)
RETURN = (0, 0, 0, False, None)
BLANK = (False, False)


def issue(book, wind, digit):
    """One outward tap. Recover the next bit of H from 3H."""
    skip, slot, q, known = wind
    exponent = book.period.bit_length()-2
    bit = digit ^ (q & 1)
    found = skip == exponent+3 and slot % 3 == 0 and bit
    token = bit, found and not known, slot // 3
    wind = (min(skip+1, exponent+3),
            (slot + (skip >= exponent)) % (3*len(book.entries)),
            (q+3*bit)//2, known or found)
    return wind, token


def turn(token, back):
    """Skip the sentinel before starting this reverse scan."""
    bit, head, phase = token
    one, two, three, seen, card = back
    if head:
        card = phase, two & (one ^ three)
    return (bit, one, two, seen or bit, card), (head, bit and not seen)


def write(book, card, marks, buf):
    phase, bit = card
    head, last = marks
    return (buf//2 + head*(1 if bit else 3)
            + last*2*(book.entries[phase][1] if bit else 0))


class Command(NamedTuple):
    card: tuple
    low: int
    high: int
    reset: int
    tag: int


def scan(book, epoch, slow):
    """Compress the four passes by visiting only the tapped positions."""
    cap = 8**stride(book)
    if (epoch < 4 or epoch & (epoch-1) or cap < 64 or
            not epoch < slow < 3*epoch):
        raise ValueError("need a dyadic epoch, two-symbol capacity and a live pulse")
    taps = epoch.bit_length()-1
    wind = BEGIN
    tokens = []
    for digit in bin(slow)[2:][::-1][:taps]:
        wind, token = issue(book, wind, int(digit))
        tokens.append(token)
    back, signs = RETURN, [BLANK]*taps
    for j in range(taps-2, -1, -1):
        back, signs[j] = turn(tokens[j], back)
    card = back[-1]
    if card is None:
        raise ValueError("missing head mark")
    buf = 0
    digits = []
    for pair in signs:
        digits.append(str(buf & 1))
        buf = write(book, card, pair, buf)
        if not 0 <= buf < 4*cap+8:
            raise AssertionError("buffer overflow")
    low = int("".join(reversed(digits)), 2)
    # Matches have the same residue, starting at relative age 4*epoch.
    def event(factor):
        ordinal = factor+buf-5
        if not 0 <= ordinal < 5*cap+8:
            raise AssertionError("bad match ordinal")
        return (4+ordinal)*epoch + low

    return Command(card, low, buf, event(cap//4), event(cap))


class Cell(NamedTuple):
    hit: bool = False
    mirror: int = 0
    tap: bool = False
    digit: int = 0
    carry: int = 0
    count: int = 0
    anchor: bool = False
    fence: bool = False
    slow: bool = False
    wind: tuple = BEGIN
    token: tuple = (0, False, 0)
    reflected: bool = False
    reply: tuple = (RETURN, BLANK)
    marks: tuple = BLANK
    pulse: bool = False
    card: tuple = (0, 0)
    buf: int = 0
    stored: int = 0
    delivered: bool = False
    high: int = 0
    same: bool = False


IDLE = Cell()
ROOT = Cell(hit=True, mirror=1, tap=True)


def gate(book, base, anchor, slow, left, here, right):
    """The radius-one update. Neither an age nor a location is supplied."""
    hit = not base and left.hit
    if hit or here.hit:
        right = IDLE
    if hit:
        here = IDLE
    mirror = (here.mirror << 1) & 7
    if not base:
        mirror |= left.mirror >> 2
    carry_in = 1 if base else left.carry
    tap = here.tap or (carry_in and (mirror & 1))
    digit = (here.digit ^ carry_in) if tap else 0
    carry = (here.digit & carry_in) if tap else carry_in
    count = min(3, here.count+carry_in) if tap else 0
    if not base:
        anchor, slow = left.anchor, left.slow
    fence = count == 2 if anchor else here.fence
    wind = BEGIN if base else left.wind
    if not base and left.tap:
        wind = issue(book, wind, left.digit)[0]
    token = issue(book, wind, digit)[1] if slow else here.token
    reflected = slow if fence else right.reflected
    reply = (RETURN, BLANK) if fence else right.reply
    if not fence and tap:
        reply = turn(token, reply[0])
    marks = reply[1] if reflected else here.marks
    pulse = reflected if base else left.pulse
    if base:
        card, buf = reply[0][-1] or (0, 0), 0
    else:
        card, buf = left.card, left.buf
        if left.tap:
            buf = write(book, card, left.marks, buf)
    stored = (buf & 1) if pulse else here.stored
    delivered = pulse if fence else right.delivered
    high = write(book, card, marks, buf) if fence else right.high
    ok = not tap or (digit ^ (not base)) == stored
    return Cell(hit, mirror, tap, digit, carry, count, anchor, fence,
                slow, wind, token, reflected, reply, marks,
                pulse, card, buf, stored, delivered, high, ok and (fence or right.same))


def lattice():
    """A small synthetic timer with stale cells, early noise and a disconnect."""
    book = Book(4, ((2, body("11")), (1, body("1"))))
    epoch, slow = 512, 3*383
    expected = scan(book, epoch, slow)
    cap = 8**stride(book)
    dirty = Cell(True, 7, True, 1, 1, 3, True, True, True, (4, 5, 2, True),
                 (1, True, 1), True, ((1, 1, 1, True, (1, 1)), (True, True)),
                 (True, True), True, (1, 1), 255, 1, True, 173, True)
    # A deliberately dirty right boundary lies beyond the eventual fence.
    row = [ROOT] + [dirty]*(epoch//4+1)
    stage = fuel = high = 0
    resets, tags = [], []
    for t in range(1, expected.tag+2*epoch+1):
        anchor = not resets and t == epoch
        beat = not resets and t > 1 and t & (t-1) == 0
        wave = not resets and (t == slow or (t < slow and t % 17 == 0))
        fuel = min(5*cap+8, fuel + row[0].same) if stage == 3 else 0
        if (stage == 0 and anchor) or (stage in (1, 2) and beat):
            stage += 1
        first = gate(book, True, anchor, wave, row[0], row[0], row[1])
        row = [first] + [gate(book, False, False, False, l, c, r)
                         for l, c, r in zip(row, row[1:], row[2:])] + [dirty]
        if first.delivered:
            high = first.high
        if (stage == 3) != (t >= 4*epoch):
            raise AssertionError(("arming", t))
        if stage == 3:
            if high != expected.high or first.same != (t % epoch == expected.low):
                raise AssertionError(("readout", t, first, expected))
            if first.same and fuel == cap//4+high-5:
                resets.append(t)
            if first.same and fuel == cap+high-5:
                tags.append(t)
    if resets != [expected.reset] or tags != [expected.tag]:
        raise AssertionError((resets, tags))
    return expected


def arithmetic(panel, word, limit):
    """Compare the three digital scans and the return with source dates."""
    program = Program(table(panel))
    tape = encode(word)
    if not tape.startswith("1") or limit < 1:
        raise ValueError("need a nonempty leading-high encoding and positive limit")
    book = Book.make(program)
    p = book.period
    stamp = p*(body(tape)+1)+1
    first = p*(1+(book.entries[0][1] << (3*len(tape))))
    epoch = p << (3*(len(tape)+1+stride(book)))
    due = first+epoch//4, first+epoch
    live = 0
    for k, (phase, v) in enumerate(program.states(tape, limit+1)):
        if not k:
            continue
        q = ((body(v)+1) << (3*k))-body(tape)-1
        end = epoch+p*q
        depth = end//2+stamp
        if (end-3*epoch//4, end) != due or alert(depth) != (not v):
            raise AssertionError(("capture", k, phase))
        if not v or k > limit:
            return live, not v
        result = scan(book, epoch, 3*depth)
        if result.card != (phase, int(v[0])):
            raise AssertionError(("card", k, phase, result.card))
        due = end+result.reset, end+result.tag
        epoch <<= 3*stride(book)
        live += 1
    raise AssertionError("missing successor")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--panel", default="0111")
    parser.add_argument("--word", default="01101")
    parser.add_argument("--limit", type=int, default=64)
    args = parser.parse_args()
    result = lattice()
    print(f"Synthetic timer reset at {result.reset} and final tag at {result.tag}")
    live, empty = arithmetic(args.panel, args.word, args.limit)
    print(f"Eight-phase arithmetic checked {live} successors, empty reached {empty}")


if __name__ == "__main__":
    main()
