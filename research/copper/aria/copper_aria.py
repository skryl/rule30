"""Finite component checks for a terminal Mirror launch."""
from functools import lru_cache

from research.copper.bellows.copper_bellows import reports
from research.copper.chant.copper_chant import PLATE, age, latch
from research.copper.refrain.copper_refrain import adjustments
from research.copper.scale.copper_scale import appointment
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.track.beacon.track_beacon import distance, walk


@lru_cache(maxsize=20)
def reference(j):
    """A small moving clock, first aligning the phases through rank j+1."""
    bias = 0
    for i in range(j+1):
        if not (walk(3, bias+(1 << i)) >> distance(i+1)) & 1:
            bias += 2 << i
    period = 4 << j
    x, states = 3, []
    for _ in range(period):
        states.append(x)
        x = walk(x, 1)
    return bias, states


def calibrate(j, ages, *, native=False):
    """Check the common shift at two synthetic ruler ages, low then high."""
    if not 3 <= j <= 15 or ages[0] % 8 != ages[1] % 8:
        raise ValueError("need a small rank and matching low age digits")
    if min(ages) < 5 or not ages[0] % 2 or max(ages) > 1 << j:
        raise ValueError("expected positive odd binary ages inside the rank")
    bias, states = reference(j)
    queries = {}

    def tap(i, t):
        n = (bias+t) % len(states)
        pos = distance(i+1)
        bit = (states[n] >> pos) & 1
        queries[n, n-pos, 1] = str(bit)
        return bit

    elapsed = (521 << j)-ages[1]
    offset = appointment(lambda t: tap(j, t), j, ages, elapsed+4)-elapsed
    contacts = tuple(tap(j, offset+elapsed+u) for u in ages)
    if contacts != ((1, 1) if ages[0] == ages[1] else (0, 1)):
        raise AssertionError(("contact", contacts))
    pins = tuple(tap(i, offset+(1 << i)) for i in range(j+1))
    if offset % 8 != 4 or pins[:2] != (1, 0) or pins[-1] != 1:
        raise AssertionError("incorrect phase")
    states2 = list(latch("101").program.states("10000000", 1))
    launch = age(j, states2[0][1])-ages[1]+adjustments(pins)[-1]
    successor = age(j+1, states2[1][1])-ages[1]
    if launch != elapsed or not 259*launch+332 < successor:
        raise AssertionError("wrong command interval")
    mode = "integer"
    if native:
        windows = sorted(queries)
        mode, bits = sample(Row("11", -1), windows)
        if bits != [queries[w] for w in windows]:
            raise AssertionError("clock cone mismatch")
    return mode, offset, contacts, launch


def plate(links, high, edit=False, tail="0"):
    """Check a separate ordinary or one-bit edited plate from its contact row."""
    x = Row(f"{PLATE | high << 31:032b}"[::-1], 41*links+1, wall(3), tail)
    due = 73+129*links
    mode, rows = sample(x, [(t, -1, 3) for t in range(2*due+400)],
                        flip=(0, 41*links+32) if edit else None)
    hit = next((t for t, w in enumerate(rows) if w[1:] == "01"), None)
    heard = reports([w[:2] for w in rows])
    return mode, hit, heard[:1]


if __name__ == "__main__":
    print("calibration", calibrate(12, (133, 517), native=True))
    print("ordinary", plate(6, 1), "flipped", plate(6, 1, edit=True))
