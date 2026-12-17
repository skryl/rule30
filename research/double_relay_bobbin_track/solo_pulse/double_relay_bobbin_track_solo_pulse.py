"""Two fixed cells distinguish a halting and a looping generated branch.

Only the diagnostic intervention needs the emission time. Whole cycles of
the upper 45 rays are skipped after checking the exact Rule 30 recurrence.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import start
from research.double_relay_bobbin_track.solo_drift.double_relay_bobbin_track_solo_drift import pack
from research.general.rule30.rule30 import Program

PROGRAM = Program(("0", "10"))
APERTURE = 44
HALF = 1 << 21
ADDRESS = "001001"


def _advance(row, ticks):
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


@lru_cache(maxsize=1)
def _master():
    q = Board(0, header(PROGRAM))
    core = int(q.header[::-1], 2)
    seed = core << (APERTURE+1-len(q.header))
    # The bit at index zero cannot affect its upper neighbors. A flip
    # commutes with every update, so two such periods restore everything.
    if _advance(seed, HALF) != seed ^ 1:
        raise AssertionError("tap period mismatch")
    return q, seed


def _jump(row, ticks):
    """Valid on the verified master orbit, including the edited branch."""
    count, remainder = divmod(ticks, HALF)
    return _advance(row, remainder) ^ (count & 1)


@lru_cache(maxsize=2)
def _at_edit(word):
    q, seed = _master()
    core, age = start(PROGRAM, word)
    # The first two applications emit 0 or nothing, then 10.
    generated = ("0" if word[0] == "1" else "")+"10"
    emitted = q.P*(launch(6, generated)-launch(0, word)+(1 << 6))
    # Independently evolve the western edge for the preparation time.
    # Its first 15 cells are closed under the westbound recurrence.
    west = int(core[::-1], 2)
    for _ in range(age):
        west = ((west << 2) ^ ((west << 1) | west)) & 0x7fff
    return age, emitted, west, _jump(_jump(seed, age), emitted)


@dataclass(frozen=True)
class Sample:
    western: int
    common: int
    emission: int
    edit_site: int
    release: int
    arrival: int
    moving_bit: int
    plain: bytes
    edited: bytes
    east: bytes


@lru_cache(maxsize=2)
def _record(source, duration):
    # These 45 ordinary ticks follow a completely silent interval.
    x, y = _jump(source, duration), _jump(source ^ 1, duration)
    a, b, east = bytearray(), bytearray(), bytearray()
    for k in range(APERTURE, -1, -1):
        a.append((x >> k) & 1)
        b.append((y >> k) & 1)
        east.append((x >> (k+APERTURE)) & 1)
        if east[-1] != ((y >> (k+APERTURE)) & 1):
            raise AssertionError("damaged trigger")
        x ^= (x >> 1) | (x >> 2)
        y ^= (y >> 1) | (y >> 2)
    return bytes(a), bytes(b), bytes(east)


def replay(word, extra=""):
    if word not in ("01", "11"):
        raise ValueError("expected 01 or 11")
    r = pack(ADDRESS+extra)
    q, _ = _master()
    age, emitted, common, source = _at_edit(word)
    delay = q.P*(r-2*body(word))
    west = -delay-(len(q.header)-1)-2*age
    received = delay+APERTURE
    plain, edited, east = _record(source, (delay-emitted) % (2*HALF))
    return Sample(west, common, emitted, emitted-received, delay,
                  received, source & 1, plain, edited, east)


def ring(center, east):
    """Uncalibrated first-high receiver. Both inputs are raw columns."""
    for k, (data, gate) in enumerate(zip(center, east)):
        if gate:
            return k if data else None
    return None


if __name__ == "__main__":
    for word in ("01", "11"):
        t = replay(word)
        print(word, "west", t.western, "source", t.emission, t.edit_site, t.moving_bit)
        print("silence", t.release, "arrival", t.arrival,
              "raw", t.plain[-1], "edited", t.edited[-1])
