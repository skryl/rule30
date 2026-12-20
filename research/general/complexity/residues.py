"""Predict one ordinary Rule 30 cell from a literal projection of the input.

Modulus 2 uses one copy per bit and modulus 3 uses two. The background,
row length, tick, output position and primary pins coincide in both cases.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_pair_trio as trio
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Panel:
    n: int
    template: str

    @property
    def tick(self):
        return 432*self.n + 430

    @property
    def site(self):
        return -204*self.n - 221

    def pins(self, modulus):
        if modulus not in (2, 3):
            raise ValueError("expected modulus 2 or 3")
        return tuple(tuple(-636*i-33-212*j for j in range(modulus-1))
                     for i in range(self.n))

    def row(self, bits, modulus):
        if len(binary(bits)) != self.n:
            raise ValueError("wrong input length")
        data = bytearray(self.template.encode())
        for sites, bit in zip(self.pins(modulus), bits.encode(), strict=True):
            for p in sites:
                data[len(data)-1+p] = bit
        return Row(data.decode(), 1-len(data))

    def predict(self, bits, modulus, backend="auto"):
        used, result = sample(self.row(bits, modulus), [(self.tick, self.site, 1)], backend)
        return used, int(result[0])


@lru_cache(maxsize=12)
def panel(n):
    """The last three zero commands cover n = 0 and fix a common output tap."""
    if n < 0:
        raise ValueError("negative input length")
    length = 636*n + 652
    # The eight preparatory steps have a range of 16 rays. All rays after
    # 31 in the all-zero stream see only repetitions of a 212-ray record.
    reference = trio.install("000").data[::-1]
    rays = reference[:32] + reference[32:244]*((length-32+211)//212)
    return Panel(n, rays[:length][::-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = panel(len(args.bits))
    print("cells", len(p.template), "tick", p.tick, "site", p.site)
    for m in (2, 3):
        used, bit = p.predict(args.bits, m, args.backend)
        print(used, "nonzero mod", m, "raw output", bit)
        if bit != int(args.bits.count("1") % m != 0):
            raise AssertionError("wrong result")


if __name__ == "__main__":
    main()
