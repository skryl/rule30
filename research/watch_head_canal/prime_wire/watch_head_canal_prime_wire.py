"""A passing delivery and a one-bit veto at a stationary receiver."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import CLOCK, SAFE, verify_safe
from research.watch_head_canal.chime.watch_head_canal_chime import DATE, FLAG, POSITIVE, SITES, WORDS

IDLE, PRIME, REQUEST = 15, 27, 8


class Result(NamedTuple):
    time: int
    panel: int
    pin: int
    first_break: int | None
    lock: int | None


def universal(register, ticks, *, locked=False):
    """Allow a fresh arbitrary upper bit every tick on a 16-cell strip."""
    states = {register}
    for i in range(ticks):
        c = CLOCK >> ((i + 4) % 13) & 1
        if not c and any(z & 1 for z in states):
            raise AssertionError(("early hit", register, i))
        states = {(((z << 1) | c) ^ (z | (z >> 1) | (a << 15))) & 65535
                  for z in states for a in (0, 1)}
    p = (ticks + 4) % 13
    if locked:
        assert p == 0 and all(z & 2047 in SAFE for z in states)
    else:
        assert not (CLOCK >> p & 1) and all(z & 1 for z in states)


def verify_choices():
    """Check every possible five-site delivery in the priming context."""
    verify_safe()
    counts = [0] * 3
    for w in range(32):
        z = 0x3003 + (w << 3)
        if not permits(w):
            universal(z, 7)
            counts[0] += 1
        elif (w & 3) == 3 and (w >> 2 & 3) in (1, 2):
            universal(z, 20)
            counts[1] += 1
        else:
            universal(z, 22 if w in (19, 31) else 9, locked=True)
            counts[2] += 1
    universal(0x395B, 20)
    assert counts == [19, 4, 9]
    return tuple(counts)


def replay(n, word=FLAG, pin=None):
    """Full light cone for an n-station route, with two optional interventions.

    The first changes four moving data cells at tick 170. The second
    diagnostic sets the single receiver site 6. Both are absent by default.
    """
    if n < 0 or word not in WORDS or pin not in (0, 1, None):
        raise ValueError("expected nonnegative distance, four bits, and optional pin 0 or 1")
    contact = 1148 + 129*n
    end = contact + 200
    row, sender = load(POSITIVE, end + 41*n)
    receiver = sender - 41*n
    saved = [None]*13
    sender_lock = panel = old = None
    for t in range(end + 1):
        if t == DATE:
            for b, prev, i in zip(word, FLAG, SITES, strict=True):
                assert (row >> (sender+i) & 1) == int(prev)
                if b != prev:
                    row ^= 1 << (sender+i)
        p = (t+n) % 13
        if t < contact and p == 4 and n > 0:
            assert (row >> (receiver+4) & 31) == IDLE
        if t == contact:
            panel = row >> (receiver+4) & 31
            old = panel >> 2 & 1
            assert p == 4 and permits(panel) and old == int(word != FLAG)
            if n > 0:
                assert (row >> (receiver+1) & 65535) == (0x30DB if not old else 0x397B)
            if pin is not None and old != pin:
                row ^= 1 << (receiver+6)
        face = row >> (receiver-3) & 15
        loss = t >= 13 and saved[p] != face >> 3
        if loss or face == BREAK or face != NORMAL[p]:
            if not loss or face != BREAK or t <= contact:
                raise AssertionError(("unexpected change", n, word, pin, t))
            return Result(contact, panel, old, t, None)
        saved[p] = face >> 3
        if (word != FLAG and sender_lock is None
                and (t <= contact or pin is None or old == pin)):
            assert not (row >> sender & 3 == 2)
            if t % 13 == 0 and row >> (sender+1) & 2047 in SAFE:
                sender_lock = t
        if t >= contact:
            if sender_lock is not None and (pin is None or old == pin):
                return Result(contact, panel, old, None, sender_lock)
            if p == 0 and row >> (receiver+1) & 2047 in SAFE:
                return Result(contact, panel, old, None, t)
        row = step(row)
    raise AssertionError(("no terminal certificate", n, word, pin))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stations", nargs="?", type=int, default=1)
    n = parser.parse_args().stations
    print("Immediate, later, locked", verify_choices())
    print("time zero x1..41 at sender", 41*n, hex(POSITIVE))
    for word in WORDS:
        v = replay(n, word)
        print(word, v, "lock with x6 high", replay(n, word, 1).lock,
              "break with x6 low", replay(n, word, 0).first_break)
