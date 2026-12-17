"""Raw single-column reconstruction for Post.Resume.Scope.

The small examples exercise input recovery and a Reader clock separately.
The full universal calendar remains a proof, not a feasible replay.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import PROGRAM, Command, tile
from research.double_relay_bobbin_track.post_reader.double_relay_bobbin_track_post_reader import parse
from research.general.rule30.rule30 import Row, binary
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack


def column(row, d, n):
    """Rule 30 on the exact n-reading cone of a fixed sensor."""
    if n < 0:
        raise ValueError("negative sample count")
    if not n:
        return ""
    x = int("".join(str(row[i]) for i in range(d+n-1, d-n, -1)), 2)
    out = []
    for i in reversed(range(n)):
        out.append(str((x >> i) & 1))
        x ^= (x >> 1) | (x >> 2)
    return "".join(out)


def restore(samples, east="", offset=0):
    """Return the initial strip and all determined readings offset sites west.

    The strip is in increasing site order. The east string starts one site
    beyond the sensor and continues with zeros. Each column loses one tick.
    """
    n = len(binary(samples))
    if not 0 <= offset <= n:
        raise ValueError("requested column outside the known triangle")
    row = int(binary(east)[::-1] or "0", 2)
    above = 0
    for t, bit in enumerate(samples):
        above |= (row & 1) << t
        row = ((row << 1) | int(bit)) ^ (row | (row >> 1))
    here = int(samples[::-1] or "0", 2)
    strip = []
    target = ""
    for k in range(n):
        if k == offset:
            target = f"{here:0{n-k}b}"[::-1]
        strip.append(str(here & 1))
        above, here = here, ((here >> 1) ^ (here | above)) & ((1 << (n-k-1))-1)
    return "".join(reversed(strip)), target


def header(payload, word):
    return initial(latch(payload), pack(word)).data


def lag(payload, width):
    if width < 0:
        raise ValueError("negative word width")
    return 37+len(header(payload, "0"*width))+width


def aligned(payload, word, west=""):
    """Use the exact literal placement, with a user-chosen finite western test strip."""
    raw = header(payload, word)
    return Row(binary(west)+raw, 38-len(west)-164-lag(payload, len(word)))


@dataclass(frozen=True)
class Reading:
    word: str
    delay: int
    receiver: str


def identify(payload, samples):
    """Read the unknown input and the receiver column from site zero alone."""
    t = binary(samples).find("1")
    if t == -1:
        return None
    if t < 164:
        raise ValueError("first high too early for this alignment")
    width = t-164
    delay = lag(payload, width)
    if len(samples) <= delay+164:
        return None
    raw, receiver = restore(samples, offset=delay)
    start = len(raw)-1-(164+delay)+38
    pos = start+3+(10-width) % 12
    word = raw[pos:pos+width]
    if raw[start:].rstrip("0") != header(payload, word):
        raise ValueError("literal header mismatch")
    return Reading(word, delay, receiver)


def _motion(x, ticks):
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def forecast(samples, period, program, word, count, east=""):
    """Recover all available Reader contacts from column 164.

    A tap is used only after its initial bit is available. The physical
    read, rather than a queue simulation, advances the two timing registers.
    The short moving bands are checked before reducing a large read time.
    """
    if period < 1 or count < 0 or not binary(word):
        raise ValueError("invalid reader parameters")
    raw, _ = restore(samples, east)
    low = 165-len(samples)
    x = int((raw+east)[::-1] or "0", 2)
    epoch = 1+body(word)
    extent = len(word)
    for i in range(count):
        if extent <= i:
            raise ValueError("the Reader requires a nonempty queue")
        scale = period << (3*i+1)
        diff = x ^ _motion(x, scale)
        if not diff:
            break
        index = diff.bit_length()-1
        tap = low+index
        if tap >= 38:
            raise ValueError("wrong header period")
        band = x >> index
        if _motion(band, scale) != band ^ 1:
            raise AssertionError("missing moving-frame period")
        turn = 105 if band & 1 else 70
        tick = period*(epoch+(3 << (3*i))) + scale*(turn+70*(38-tap))
        bit = _motion(band, tick % (2*scale)) & 1
        yield Command(i, tick, tick+tap, tap, bit)
        emitted = program.rules[i % len(program.rules)] if bit else ""
        epoch += ((3-2*bit) << (3*i)) + (body(emitted) << (3*extent))
        extent += len(emitted)


def queue(period, cmd):
    """Reader.Leak recovery from just scale, rank, time and site."""
    return parse(cmd.tick // (period << (3*cmd.rank+1)) - 70*(38+cmd.tick-cmd.site))


if __name__ == "__main__":
    for w in ("0", "101", "00110010"):
        x = aligned("001", w, "1100011")
        sample = column(x, 0, 2048)
        result = identify("001", sample)
        print("first high", sample.index("1"), "input", result.word, "lag", result.delay,
              "receiver bits", len(result.receiver))
    for w in ("01", "11"):
        x = tile(0, "010110101001101", w)
        sample = column(x, 164, 161)
        for contact in forecast(sample, 4, PROGRAM, w, 4):
            print("initial", w, contact, "queue", queue(4, contact))
