"""A growing raw Queue writes 11. A six-cell contact drives the 13-tick alarm.

Run the full ordinary trajectory. The optional diagnostic changes exactly
one of the input fields at the stated tick on a separate copy.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, slab
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.compass_queue.overview.compass_queue import evolve, launch
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE

# Little-endian sites 1..6264. No time or phase argument enters the seed.
SEED = 0x8fab80dba58b0e0cf2dc1d5507b7b3afb391a8548f37f3eb42d4c38c334dba9de9fdddabce364bd2b4a96a54b5f3c0d190b16e361a199dcf7c58993ec4ea973f6ee5e4e5d6bc9cbf1dc1a9b32414f5e7e2177cfdab273ac71d261ca13744a9dbe1783bfacc41b9c61601081aa390c0399e7de819874f370a1d7f2b6dba2cd0c4cd271d1b69b4dba0af0e8e92ce31a71fc5c5dfc3160f6efab3f39c81aed0ef7a8ee420b32aebe3e80f31d6e1466beb3614f02826d3a9b3b420de6deaae7903ed45af3e08b9cba6b1ee31dffe2d59eb120a601e7111e58d6200190940915ff4e0da75c3847388dcc08ad7053657ef005543a5f242a60941374027f9a125b7ca75b478eb69cd3fa5339d0cdebc28071fed09e04fbff140d7ba71af83f73690da669cf13082a0d28be2c3365755ce04212b5f804088409268b84948d9ad81e0ac62d0a5ccf740df25192fb19899f5e8b405ca040b0d6e70251aae389d24308742edfb3cb38d0032bd23498e42e475785eec80e53d695556f87cf73d6e4d7ffa122bcc593b85e3fd0b19342ea54fc202b1f97e64d5ef0cb7acccad06f91c20fbef3671eb94c5da02ed23d3839fd292d3aa773c6965fd521e6f4a26b7c73617ef6682d7e7aa306f5e3c127f242bf6c7d82d325b643b046f32276d50115328c4869a0c1466dffe597ff3a80b0f48d8c4bd4cf0df079f5558ee6151c5a55711d35ec14115a9b5edef05c856bcc18ff683978737998308f1b97cd2101aa761bc1c69dc12fb6e7eca722db12196caf9ee2b65f10e166681428d0c1f0d2eb07e6bbddc4da25ef80e4fda4a08fdc46415970469c2a25187c6c34f9aa6227d299f8f7b553829d62c6afb2f68d524399f4ea7c7370439b03048b6e82ac6dc398bda33130a23b6c7019c45147e5eaae3e25b0e98b2170a2291d37f73ae4587b9c3e71825474af6ed92f9e23bfffd890e6e56cd79345e9de6f7056ccf552eba52c003252f04c2e3ccc5ee0c27c797d70de3b72e2a1ff244cbc5607a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c
BAND = {"00": 0x12CCCFD13B, "01": 0x12CCD9913B,
        "10": 0x12CFE4393B, "11": 0x12CFFF713B}


def install(n, bit):
    if bit not in (0, 1) or n < 0:
        raise ValueError("need nonnegative distance and one bit")
    east = SEED if bit else SEED ^ (1 << 6259)
    return slab(n) | (east << (533*n))


def contact_age():
    return 2*(launch(3, "11")-launch(0, "1"))


def probes():
    """Compute tap addresses independently from the unedited positive seed."""
    return tuple((SEED ^ evolve(SEED, 2 << j)).bit_length() for j in (1, 4, 7, 12))


def source(k):
    """Command k of the unbounded positive run, in ordinary ticks."""
    if k < 0:
        raise ValueError("negative command")
    tape = "1"*(1+k)
    return 2*(launch(3*k, tape)-launch(0, "1")), tape


def stencil(row, zero, site, width, value):
    if value < 0 or value >= 1 << width:
        raise ValueError("field too wide")
    pos = zero+site
    return (row & ~(((1 << width)-1) << pos)) | (value << pos)


class Result(NamedTuple):
    first_six_high: int | None
    contact_bits: str
    packet_at_938: bool
    first_break: int | None


def replay(n=0, bit=1, *, table=None, contact=None, pair=None, ticks=None):
    """The local contact is watched through the first append. The stationary
    alarm is checked through the horizon or its first occurrence."""
    if sum(v is not None for v in (table, contact, pair)) > 1:
        raise ValueError("choose at most one diagnostic")
    if pair is not None and pair not in BAND:
        raise ValueError("unknown pair")
    x = install(n, bit)
    if ticks is None:
        ticks = 23256+1677*n
    if ticks < 938:
        raise ValueError("need at least 938 ticks for the local replay")
    row, zero = load(x, ticks)
    b = 533*n+7093
    history = [None]*13
    first = None
    packet = False
    for t in range(ticks+1):
        if t == 1 and table is not None:
            row = stencil(row, zero, b-829, 2, table)
        if t == 866 and contact is not None:
            row = stencil(row, zero, b+21, 6, contact)
        if t == 866 and pair is not None:
            row = stencil(row, zero, b+12, 24, (BAND[pair] >> 11) & ((1 << 24)-1))
        if t <= 866:
            six = (row >> (zero+b+21)) & 63
            if six == 63 and first is None:
                first = t
        if t == 938:
            packet = ((row >> (zero+b+1)) & 65535) == PACKET
        face = (row >> (zero-3)) & 15
        if face != NORMAL[t % 13]:
            if face != BREAK or t < 13 or history[t % 13] == face >> 3:
                raise AssertionError(("unexpected phase loss", t, face))
            return Result(first, f"{six:06b}"[::-1], packet, t)
        history[t % 13] = face >> 3
        row = step(row)
    return Result(first, f"{six:06b}"[::-1], packet, None)


def check_gate():
    """Verify each incorrect assignment enters the invariant set at tick 901."""
    row, origin = load(SEED, 938)
    for _ in range(866):
        row = step(row)
    p = origin+7093
    if row >> (p+1) != BAND["11"]:
        raise AssertionError("append row")
    for v in range(63):
        z = stencil(row, origin, 7114, 6, v)
        for _ in range(35):
            z = step(z)
        if ((z >> (p+1)) & 2047) not in SAFE:
            raise AssertionError(("lock", v))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", choices=(0, 1), type=int)
    parser.add_argument("--periods", type=int, default=0)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--table", type=int, choices=range(4), help="two raw bits, low site first")
    group.add_argument("--contact", type=int, help="six-site value from 0 to 63")
    group.add_argument("--pair", choices=BAND, help="replace the entire comparison band")
    args = parser.parse_args()
    print("positive taps from western cut", probes())
    print("positive first append tick", contact_age())
    print("through tick", 23256+1677*args.periods,
          replay(args.periods, args.bit, table=args.table, contact=args.contact, pair=args.pair))
