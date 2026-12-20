"""Replay a programmable literal-input launch or the full four-phase wake.

The 60-site field is periodic on both sides. The on-orbit detector
looks for the first vertical 101 at site zero. Its timestamp is the
start of the three-tick word. Optional single-cell edits are separate
control experiments.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


# Bit zero is the leftmost cell of each packed word.
TILE = 0xFB864A183C74543
TEMPLATE = 0x430E410ADEE5921B2AB9FC10963C7EA15C280F1A445DA7FC310298FA0605C93
MASKS = (
    0x900000000080000, 0x80000000000, 0x40200000, 0x2000000,
    0x2080000080000, 0x0, 0x100000000080000, 0x1000000004000000,
    0x2000000080000, 0x40000000000, 0x100000004200000, 0x800000000,
    0x80000, 0x2000000000000, 0x42200000, 0x4000000,
)
# Extra command sites for the four-phase launch. The tail after the
# 252-site template is ordinary stock, including the next 848 sites.
EXTRA = (
    0, 0, 1 << 40, 1 << 62, 0, 1 << 51, 0, 0,
    1 << 64, 1 << 56, 0x800000020000, 0, 1 << 54, 0, 1 << 28, 0,
)
INDEX_BITS = 0x75D659D265C649EAB51E3912A586A92A
TAPS = (2, 114, 72, 16, 91, 71, 97, 83, 62, 73, 75, 64, 7, 76, 70, 0)


def bits(w, width):
    return f"{w:0{width}b}"[::-1]


PATCH = (
    (
        bits(0x1D32E5EC53397084174B60BB74756CCD3C7B80FCEC8C8A356FD209AE056D4B2CB3D1B6E661411702A40282C33D6B3BCCFC4E2D19F2354ACEE6539DB0E6B5406F7D2E102DC569922531003AF254413, 626),
        bits(0xBB43A2A2A991BA996CBEDFD0D9FF0776D24205091340CABC73CC03F3BE3458F93A4379D7D4EC6E047FDDEA2D0D32E415FA565540686441E5DFAD0A5912E43C1984417A7882D5922531003AF254413, 629),
        bits(0x26E730ECAB0B93C75E2D74E05FFD43EF55E02F0BA480E6BE09F35F98B852FFFDD34E305206C317FE40282C33D6B3BCCFC4E2D19F2354ACEE6539DB0E6B5406F7D2E102DC569922531003AF254413, 630),
        bits(0x11BC1EC286800A7857AB40602CE948BF25EA14FE1AEABC427C94780C52B4A92620BE1E05E133EA5C47FDDEA2D0D32E415FA565540686441E5DFAD0A5912E43C1984417A7882D5922531003AF254413, 630),
    ),
    (
        bits(0x107D21B5C4D9A1447633F5CC5DD18DD4C92B62B7D0DE6A99CC1E49B838BFCF8FF7308E3022D380B15A9AB323449DAFCD0340F73A174290D4E849A6DD895E3E243DFB7AE5990F28310298FA0605E93, 628),
        bits(0x2F197E9EACE0D78435E07456C7D43141E15BBD1B972F4BB48349859E70ED6CB3E2C00FA34A2842A3FCA20C4EC164CA9430E410ADEE5921B2AB9FC10963C7EA15C280F1A445DA7FC310298FA0605E93, 630),
        bits(0xD464E65FDCFFAAFCE71EF8B0EC3CD8394D6B2CD573D9373A2717E432A98E4ED39041FDBA3602DCDE5A9AB323449DAFCD0340F73A174290D4E849A6DD895E3E243DFB7AE5990F28310298FA0605E93, 629),
        bits(0x27359E8E9CF0ACFF9DACB5F770F8024AF91A34E87EDE2702AA179346635C8223D5C3563238E9AD03A20C4EC164CA9430E410ADEE5921B2AB9FC10963C7EA15C280F1A445DA7FC310298FA0605E93, 622),
    ),
)


def rail(j, data):
    """Place a finite patch starting at j in the indicated phase of the field."""
    stock = bits(TILE, 60)
    r = len(data) % 60
    return Row(data, j, stock[::-1], stock[r:]+stock[:r])


def live(m, b, i):
    """Embedded register with a retained bit and two-bit counter."""
    if m < 0 or b not in (0, 1) or i not in range(4):
        raise ValueError("expected a nonnegative distance, a bit and a phase in 0..3")
    return rail(60*m, PATCH[b][i])


def load(m, g, b, c):
    """Install command g, direct raw operands b and c, and no computed answer."""
    if m < 24 or g not in range(16) or b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected distance >=24, a four-bit opcode and two input bits")
    data = (TEMPLATE ^ MASKS[g]) | (b << 9) | (c << 20)
    return rail(60*m, bits(data, 252))


def full(m, g, b, c):
    """Execute the indicated two-input gate into the low phase of a full wake."""
    if m < 0 or g not in range(16) or b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected a nonnegative distance, a four-bit opcode and two bits")
    data = (TEMPLATE ^ MASKS[g] ^ EXTRA[g]) | (b << 9) | (c << 20)
    return rail(60*m, bits(data, 252))


def _literal(m, mask, pin, b, c, d):
    if m < 0 or any(v not in (0, 1) for v in (b, c, d)):
        raise ValueError("expected a nonnegative distance and three input bits")
    data = (TEMPLATE ^ mask) | (b << 9) | (c << 20) | (d << pin)
    return rail(60*m, bits(data, 252))


def triple(m, b, c, d):
    """Three independently writable inputs become b, c and even parity."""
    return _literal(m, MASKS[10] ^ EXTRA[10], 19, b, c, d)


def majority(m, b, c, d):
    """Three independently writable inputs become b, majority and inverted d."""
    return _literal(m, MASKS[8] ^ EXTRA[8], 15, b, c, d)


def adder(m, b, c, d):
    """A single full-adder launch with raw operands and retained first input."""
    return _literal(m, 0x200000001C00000, 30, b, c, d)


def alarm(row, through, *, backend="auto"):
    """Find the first 101, then read the two outputs from that event's first row."""
    engine, end = first(row, "101", through, backend, vertical=True)
    if end is None:
        return engine, None, ""
    t = end-2
    _, values = sample(row, [(t, 4, 1), (t, 69, 1)], backend)
    return engine, t, "".join(values)


def visit(row, t, j, rounds, *, flip=None, backend="auto"):
    """At every round read the 16 simultaneous gates of the smaller pair."""
    grid = [(t+90*k, j-30*k+z, 1) for k in range(rounds) for z in TAPS]
    engine, raw = sample(row, grid, backend, flip=flip)
    return engine, tuple("".join(raw[s:s+16]) for s in range(0, len(raw), 16))


@lru_cache(maxsize=1)
def addresses():
    """Reconstruct the first occurrence of every three-variable truth table."""
    rows = [list(map(int, p)) for group in PATCH for p in group]
    ports = {}
    for t in range(6):
        for k, values in enumerate(zip(*rows)):
            gate = sum(v << i for i, v in enumerate(values))
            ports.setdefault(gate, (t, t+k))
        rows = [[a ^ (b | c) for a, b, c in zip(r, r[1:], r[2:])] for r in rows]
    return tuple(ports[g] for g in range(256))


def gates(row, t=0, j=0, *, backend="auto"):
    """Read one actual raw cell per ternary truth table in opcode order."""
    ports = addresses()
    order = sorted(range(256), key=ports.__getitem__)
    engine, data = sample(row, [(t+ports[g][0], j+ports[g][1], 1) for g in order], backend)
    output = dict(zip(order, data, strict=True))
    return engine, "".join(output[i] for i in range(256))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--distance", type=int, default=24)
    cli.add_argument("--opcode", type=int, default=6)
    cli.add_argument("--phase", type=int, help="install a full wake instead of a literal opcode")
    cli.add_argument("--b", type=int, default=1)
    cli.add_argument("--c", type=int, default=0)
    cli.add_argument("--rounds", type=int, default=6)
    args = cli.parse_args()
    m = args.distance
    if args.phase is None:
        row = load(m, args.opcode, args.b, args.c)
    else:
        row = live(m, args.b, args.phase)
    engine, start, pins = alarm(row, 180*m+10)
    print(engine, "first vertical 101 starts", start, "sites 4 and 69", pins)
    if start is not None:
        _, outputs = visit(row, start-4, 0, args.rounds)
        print("round   b phase  all 16 gates")
        for k, data in enumerate(outputs):
            print(f"{k:5}   {data[12]}   {data[10]}    {data}")


if __name__ == "__main__":
    main()
