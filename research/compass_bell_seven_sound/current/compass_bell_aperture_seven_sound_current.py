"""Replay the 13-tick receiver and Tide's source arithmetic.

The source check covers the actual commands through the proposed mark.
The packed Rule 30 check starts at a small synthetic contact row. Lean
handles the full trajectory, including the astronomical installation.
"""
from argparse import ArgumentParser

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL, PULSE
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, tick, verify_safe
from research.watch_head_canal.tide.watch_head_canal_tide import batch

PLATE = 0x6663BC


def audit_case(marked, extra=None):
    """Exhaust every incoming eastern bit, discarding high cells as needed."""
    if marked not in (False, True) or extra not in (None, 0, 1):
        raise ValueError("expected binary values")
    if marked != (extra is not None):
        raise ValueError("split only the marked case")
    value = PLATE | (marked << 32)
    width = 33
    if extra is not None:
        value |= extra << width
        width += 1
    words = {value}
    for i in range(57 if marked else 46):
        c = (CLOCK >> ((i+6) % 13)) & 1
        if not c and any(w & 1 for w in words):
            raise AssertionError("early hit")
        words = {tick(w | (b << width), c) & ((1 << width)-1)
                 for w in words for b in (0, 1)}
        diff = 0
        first = min(words)
        for w in words:
            diff |= w ^ first
        if diff:
            shared = (diff & -diff).bit_length()-1
            width = min(width, shared+6)
            words = {w & ((1 << width)-1) for w in words}
    if marked:
        if width < 16 or any(w & 65535 != PACKET for w in words):
            raise AssertionError("packet missing")
    elif width < 11 or any(w & 2047 not in SAFE for w in words):
        raise AssertionError("unprotected lock")
    return width, len(words)


def verify():
    verify_safe()
    return [audit_case(False), audit_case(True, 0), audit_case(True, 1)]


def date(contact, station=0):
    if min(contact, station) < 0:
        raise ValueError("negative time or station")
    return 130*contact+961+1677*station


def replay(contact, station, marked, suffix, reset=False):
    """Start at the prepared contact. Suffix begins one site beyond the tap."""
    if reset and not marked:
        raise ValueError("an active packet is required to test reset")
    if suffix < 0:
        raise ValueError("negative suffix")
    due = date(contact, station)
    horizon = due-contact+72
    base = 41*(contact+7+13*station)
    origin = horizon+4
    wall = sum(((COLUMNS[i % 533] >> 6) & 1) << (origin+base-i)
               for i in range(origin+base+1))
    words = PLATE | (marked << 32) | (suffix << 33)
    row = wall | (words << (origin+base+1))
    previous = [None]*13
    for i in range(horizon+1):
        t = contact+i
        face = (row >> (origin-3)) & 15
        old = previous[t % 13]
        previous[t % 13] = face >> 3
        if face == PULSE:
            pin = (row >> (origin+4)) & 1
            if pin == 0:
                if not marked or t != due-12:
                    raise AssertionError("unexpected low pin")
                if reset:
                    row |= 1 << (origin+4)
                    marked = False
            elif marked and t == due-12:
                raise AssertionError("missed active pin")
        if face != NORMAL[t % 13]:
            if not marked or t != due or face != BREAK or old != 1:
                raise AssertionError(("unexpected phase change", t, face, old))
            return t
        row = (row << 1) ^ (row | (row >> 1))
    if marked:
        raise AssertionError("missed mark")
    return None


def contacts(prefix, depth):
    """Same raw length and final tape, varying numbers of complete passes."""
    for length, d, k, payload, tick_at, _ in batch(prefix, depth):
        yield length, d, k, payload, tick_at, date(tick_at)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix")
    parser.add_argument("depth", type=int)
    args = parser.parse_args()
    print("Receiver checks (surviving width, cases)", verify())
    for item in contacts(args.prefix, args.depth):
        length, rounds, command, tape, contact, report = item
        print(length, "bits", rounds, "full halvings, command", command,
              "tape", tape, "contact bits", contact.bit_length(),
              "first break bits", report.bit_length())
    for a in (False, True):
        print("Synthetic contact 13, station 1, marked", a,
              "first break", replay(13, 1, a, 0xFFAA))
