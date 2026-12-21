"""A programmable gate on a live count's selected bit and its bit 2.

The two first-stage panels keep the quotient on a 48-tick clock. A 20-ray
panel pairs successive periods and combines that quotient's low bit with
the surviving marker bit. Timing is relative to the end of the count.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal import PULSE, STOCK
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned import (
    Q, _advance, unscan,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LOW = int(
    "3C2E1DE60B72756EF1D43116FFAD875A4D571B3B41C3AF673C7CEF53F795E7DD3CCF2C60539931A0"
    "74EAC4707387CC5D20C51DED7256E7C51D3E6AD235AAA97EAB123E28F8BC62F18BA8F8BA8F8A3E2F"
    "18BC62F18BA8F8BC62F18BC62F18BA8F8BA8", 16)
HIGH = int(
    "1C3AF673C7CEF53F795E7DE63AEA6E2B382DE89B97A15650B89CD808F55A89A8090639E415D89233"
    "615F11E6DE32AB07FB4FCEABC9DAA842EA3E2F18BC62F18BC62EA3E2F18BA8F8BC62F18BA8F8BC62"
    "F18BA8F8BC62F18BC62F18BA8F8BA8", 16)
WIDTH = (783, 759)
DELAY = (498, 486)
TABLE = (
    0x94AF3, 0xE4AF3, 0x44AF3, 0xB4AF3, 0x04AF3, 0xBCAF3, 0x66AF3, 0xA4AF3,
    0x24AF3, 0xE6AF3, 0x3CAF3, 0x84AF3, 0x34AF3, 0xC4AF3, 0x64AF3, 0x14AF3,
)
RESET = field("110110100110110100000")


@lru_cache(maxsize=32)
def entrance(i):
    if not isinstance(i, int) or i < 0:
        raise ValueError("expected a natural count")
    raw = f"{HEAD[0]:016b}"[::-1] + field("0000")*i
    return _advance(raw, 24*i)


@lru_cache(maxsize=2)
def wiring(which):
    if which not in (0, 1):
        raise ValueError("expected bit 0 or 1")
    raw = f"{(LOW, HIGH)[which]:0{WIDTH[which]}b}"[::-1]
    prior, bits = unscan(Q*20, raw)
    offset = (30, 42)[which]
    lead = ((PULSE[offset:]+PULSE[:offset])*11)[:DELAY[which]]
    return RESET + bits, prior + lead


def install(which, rays):
    head, history = wiring(which)
    return head + unscan(history, rays)[1]


@lru_cache(maxsize=32)
def program(which, table):
    if table not in range(16):
        raise ValueError("expected a four-bit truth table")
    return install(which, f"{TABLE[table]:020b}"[::-1])


def seed(i: int, which: int, table: int) -> Row:
    bits = entrance(i) + program(which, table)
    return Row(bits[::-1], 1-len(bits))


def probe(i, which):
    t = 240 + DELAY[which] + 48*(i//4) + 108
    n = 16 + 56*i + 354 + WIDTH[which] + 19
    return t, t-n, 1


def answer(i, which, table):
    # Entries from most significant to least, indexed by (bit 2, selected bit).
    idx = 2*((i >> 2) & 1) + ((i >> which) & 1)
    return (table >> (3-idx)) & 1


def observe(i, which, table, backend="auto"):
    name, values = sample(seed(i, which, table), [probe(i, which)], backend)
    return name, int(values[0])


def chain(i, which, repeats, backend="auto"):
    """Replay the undisturbed 48-tick signal at each successive station."""
    width = 82*repeats
    bits = entrance(i) + install(which, (STOCK*(repeats//8+1))[:width])
    n = 16 + 56*i + 354 + WIDTH[which]
    t = 240 + DELAY[which] + 48*(i//4) + 95
    probes = [(t+54*j, t+54*j-(n+82*j-1), 1) for j in range(repeats+1)]
    engine, values = sample(Row(bits[::-1], 1-len(bits)), probes, backend)
    return engine, "".join(values)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("count", type=int, nargs="?", default=37)
    p.add_argument("--backend", default="auto")
    p.add_argument("--which", type=int, choices=(0, 1), default=0)
    args = p.parse_args()
    i, which = args.count, args.which
    engine, taps = chain(i, which, 8, args.backend)
    bit = (i >> which) & 1
    assert taps == str(1-bit)*9
    print(f"{engine}  count {i}  48-tick quotient {i//4}  repeated complement {taps}")
    print(f"inputs  {(i >> 2) & 1}{bit}  96-tick quotient {i//8}")
    t, z, _ = probe(i, which)
    for gate in range(16):
        _, got = observe(i, which, gate, args.backend)
        assert got == answer(i, which, gate)
        print(f"table {gate:04b}  tick {t}  site {z}  output {got}")


if __name__ == "__main__":
    main()
