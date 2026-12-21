"""A stationary 15-site detector for positive-literal five-state programs."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_receiver import BELL, LEFT, rotor
from research.general.complexity.positive import Plan, emit, parse
from research.general.orbits.orbits import cone, first
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

DRIVE = "213030303230"


def chain(d):
    """Test for label 2, add 15+5*d pulses and another d on a hit."""
    if not isinstance(d, int) or d < 0:
        raise ValueError("expected a nonnegative integer weight")
    return "004233"+"33"*d+"0000"


def release(d, label):
    """Check the amplifier without assuming anything about future input trits."""
    if label not in range(5):
        raise ValueError("invalid register")
    marker = prime.PATTERNS[label]
    total = 0
    for tile in chain(d):
        gain, marker = prime.advance(int(tile), marker)
        total += gain
    if not marker.startswith("20020201222"):
        raise AssertionError("failed to restore M0")
    return total


@dataclass(frozen=True)
class Panel:
    """Fixed data and positive sites, indexed in execution order."""
    cutoff: int
    blank: Row
    sites: tuple[int, ...]

    def load(self, bits):
        if len(binary(bits)) != len(self.sites):
            raise ValueError("expected exactly one bit per command")
        data = bytearray(self.blank.data, "ascii")
        for p, bit in zip(self.sites, bits.encode()):
            data[p-self.blank.start] = bit
        return Row(data.decode(), self.blank.start, self.blank.left, self.blank.right)

    def watch(self, bits, *, extra=0, backend="auto"):
        """Scan one window on every row. On the capped panel, cutoff suffices."""
        if extra < 0:
            raise ValueError("extra observation length must be nonnegative")
        end = self.cutoff + (120 if self.blank.left == "0" else 0)
        return first(self.load(bits), BELL, end+extra, backend)


@lru_cache(maxsize=8)
def station(n):
    """The uncapped zero-background machine. Both outcomes report, 168 ticks apart."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative command count")
    prefix = finger.START+finger.BLOCKS[0]*n
    rays = tuple(36+finger.PIN+finger.WIDTH*i for i in range(n))
    return receiver(prefix, 565*n, rays)


def receiver(prefix, charge, rays):
    """Finish any five-state script of fixed charge. Label 2 gets the late signal."""
    pad = 13*(1+charge) % 20
    epochs = (1+charge+3*pad)//20
    corner = len(prefix)+756+56*pad
    extent = corner+100344+168*(4*epochs+9)
    anchor = corner+25282-LEFT
    supply = chain(5)+"0000"*pad+rotor.scan.MEDIUM.front+"1"
    fields = "".join(finger.PHASE[int(t)] for t in supply)
    if len(prefix+fields) != corner+18844:
        raise AssertionError("incorrect supply length")
    need = extent+1-len(prefix)-len(fields)
    bits = prefix+fields+(finger.PHASE[0]*((need+13)//14))[:need]
    blank = Row(bits[::-1], anchor-extent)
    sites = tuple(anchor-ray for ray in rays)
    if any(blank[p] for p in sites):
        raise AssertionError("nonzero command site")
    return Panel(65470+672*epochs, blank, sites)


@lru_cache(maxsize=8)
def layout(n):
    """Close the receiver according to length alone, before injecting any inputs."""
    return guard(station(n))


def guard(panel):
    """Install the checkerboard that permanently blocks the late branch."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin before preparing the cutoff")
    d, row = panel.cutoff, panel.blank
    patch = _inverse("10", d, (DRIVE*((d+11)//12))[:d])
    data = patch+cone(row, -d, row.start+len(row.data))
    return Panel(d, Row(data, -4*d-2, "01"), panel.sites)


def compile_formula(source):
    """Reverse the terminal polarity. A true formula gets the earlier bell."""
    return Plan(tuple(emit(parse(source), neg=False)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("formula", help="atoms, 0, 1, ~, & and |")
    parser.add_argument("--high", nargs="*", default=[])
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--size", action="store_true")
    args = parser.parse_args()
    plan = compile_formula(args.formula)
    n = len(plan.pins)
    print(n, "commands,", len(plan.positions()), "positive literal sites")
    if args.size:
        return
    panel = layout(n)
    high = set(args.high)
    used, hit = panel.watch(plan.commands(high), backend=args.backend)
    print(used, "first arrival", hit, "through", panel.cutoff, "at sites 0..14")
    if hit != (None if plan.check(high) else panel.cutoff-48):
        raise AssertionError("unexpected stationary report")


if __name__ == "__main__":
    main()
