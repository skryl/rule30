"""Two independent input cells, two real mark dates and one fixed Rule 30 clock.

The default replay reads a raw orbit. Diagnostic assignments run separately.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, verify_safe
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk


RULES = ("01", "1", "")
TOP = 3917
WORDS = ("00", "01", "10", "11")
# Offsets from 41*n. A stage sets all its listed cells simultaneously.
EARLY = ((6, (3935,)), (42, (3970,)))
LATE = ((82, (4011, 4010, 4003)), (94, (4022, 4015)), (118, (4039,)),
        (454, (4374, 4372)), (550, (4468,)))
RACE = ((42, (3970,)), (550, (4468,)))
DECOY = ((46, (3974,)),)


class Certificate(NamedTuple):
    send: bool
    tick: int
    station: int

    def first_loss(self, n):
        return self.tick + 129*(self.station+n) + 1 if self.send else None


EXPECTED = {
    "00": Certificate(False, 600, 93),
    "01": Certificate(True, 1752, 90),
    "10": Certificate(True, 652, 108),
    "11": Certificate(False, 937, 92),
}


@cache
def east(phase):
    """The next 5330 eastern cells if the periodic medium were continued."""
    word = sum((x >> phase & 1) << j for j, x in enumerate(reversed(COLUMNS)))
    return sum(word << (533*i) for i in range(10))


def _inverse_byte(pair, byte):
    for i in reversed(range(8)):
        pair = (pair << 1) | ((byte >> i & 1) ^ bool(pair & 3))
    return pair & 255


@cache
def base():
    """Reconstruct the same constant lower 3917 bits as CounterpointField."""
    table = tuple(tuple(_inverse_byte(c, b) for b in range(256)) for c in range(4))
    width = 41*108
    row = (east(550 % 13) & ((1 << width)-1)) | (0x781551329C << width)
    row |= walk(0xDA06E, 550) << (width+39)
    data = bytearray(row.to_bytes((row.bit_length()+7)//8, "big"))
    for _ in range(550):
        carry = 0
        for i, byte in enumerate(data):
            carry = data[i] = table[carry & 3][byte]
    return (int.from_bytes(data, "big") >> 550) & ((1 << TOP)-1)


def install(word):
    """The two input sites are 41*n+3931 and 41*n+3929."""
    if word not in WORDS:
        raise ValueError("expected a two-bit input")
    a, b = map(int, word)
    return base() | ((0xD806E | (a << 13) | (b << 11)) << TOP)


def tapes(word):
    """Check literal tape at every genuine launch on the two marked inputs."""
    if word not in ("01", "10"):
        raise ValueError("expected a marked input")
    x = install(word)
    assert x >> 3934 == walk(x, 2) >> 3934 == 6
    tape, out = word, []
    for k in range(6):
        t = 2*(age(k, tape)-age(0, word))
        sites = tuple((x ^ walk(x, 2 << j)).bit_length()+t
                      for j in range(k+1, k+1+len(tape)))
        value = walk(x, t)
        assert tape == "".join(str(value >> (s-1-t) & 1) for s in sites)
        out.append((t, sites, tape))
        if k % 3 == 2 and tape[0] == "1":
            assert tape == "1"
            return tuple(out)
        tape = tape[1:] + (RULES[k % 3] if tape[0] == "1" else "")
    raise AssertionError("missing mark")


def _endpoint(x, t):
    # The first difference determines the last complete 41-cell chunk.
    d = x ^ east(t % 13)
    if not d:
        return None
    j = ((d & -d).bit_length()-1)//41
    phase = (t-j) % 13
    z = x >> (41*j)
    if phase == 11 and z & 65535 == PACKET:
        return Certificate(True, t, j)
    if not phase and z & 2047 in SAFE:
        return Certificate(False, t, j)
    return None


def replay(n, word):
    """Run unaltered Rule 30, checking every comparison and packet station."""
    if n < 0:
        raise ValueError("expected a nonnegative station count")
    x = install(word)
    cert = EXPECTED[word]
    end = cert.first_loss(n) or cert.tick
    row, sender = load(x, end+41*n)
    origin = sender-41*n
    saved = [None]*13
    for t in range(end+1):
        if t < cert.tick:
            assert row >> sender & 3 != 2
        if t == cert.tick:
            assert _endpoint(row >> (sender+1), t) == cert
        if cert.send and t >= cert.tick and (t-cert.tick) % 129 == 0:
            j = cert.station-(t-cert.tick)//129
            assert row >> (sender+41*j+1) & 65535 == PACKET
        p = (t+n) % 13
        face = row >> (origin-3) & 15
        high = face >> 3
        broken = t >= 13 and saved[p] != high
        three = t >= 2 and high == saved[(p-1) % 13] == saved[(p-2) % 13] == 0
        two = t >= 9 and high == saved[(p-9) % 13] == 0
        assert broken == three == two == (face == BREAK) == (t == cert.first_loss(n))
        assert face == (BREAK if broken else NORMAL[p])
        saved[p] = high
        row = step(row)
    return cert.first_loss(n)


def diagnostic(word, stages, bits, *, after=0):
    """Check an intervention until a certified packet or permanent lock."""
    x = install(word)
    if len(bits) != sum(len(sites) for _, sites in stages) or set(bits)-{"0", "1"}:
        raise ValueError("expected one bit per site")
    edits = dict(stages)
    start = max(after, max(edits, default=0))
    values = iter(map(int, bits))
    for t in range(1753):
        for j in edits.get(t, ()):
            x ^= ((x >> (j-1) & 1) ^ next(values)) << (j-1)
        if t >= start and (cert := _endpoint(x, t)):
            return cert
        c = CLOCK >> (t % 13) & 1
        assert c or not x & 1
        x = ((x << 1) | c) ^ (x | (x >> 1))
    raise AssertionError("no endpoint in the checked interval")


def check_all():
    """Exercise both full tape schedules and the shared contact pair."""
    for word, stages in (("01", EARLY), ("10", LATE)):
        log = tapes(word)
        assert tuple((t, sites) for t, sites, _ in log[1:]) == stages
        real = "".join(tape for _, _, tape in log[1:])
        for digits in product("01", repeat=len(real)):
            bits = "".join(digits)
            cert = diagnostic(word, stages, bits)
            assert cert.send == (bits == real)
            if cert.send:
                assert cert == EXPECTED[word]
    for word, bits in product(WORDS, repeat=2):
        u, v = map(int, bits)
        yes = {"00": False, "01": u, "10": u and v, "11": not u}[word]
        assert diagnostic(word, RACE, bits).send == yes
    assert diagnostic("10", DECOY, "0") == Certificate(False, 899, 93)
    assert diagnostic("10", DECOY, "1") == EXPECTED["10"]
    for h in range(64):
        if h not in (11, 39, 50, 51):
            cert = diagnostic("10", LATE[:3], f"{h:06b}", after=550)
            assert not cert.send and cert.tick + 41*cert.station + 11 <= 4825


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stations", type=int, nargs="?", default=0)
    parser.add_argument("--all", action="store_true", help="also check diagnostic assignments")
    args = parser.parse_args()
    verify_safe()
    for w in WORDS:
        if w in ("01", "10"):
            print(w, "tape contacts", tapes(w))
        print(w, EXPECTED[w], "first loss at site zero", replay(args.stations, w))
    if args.all:
        check_all()
        print("All diagnostic assignments passed")
