"""Single-test first-mark contact on two equally long sparse tag inputs."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.depth.forward_loom_depth import raw
from research.forward_loom.phase.forward_loom_phase import PERIOD
from research.general.sparse_tag.sparse_tag import U, D, deadline


@dataclass(frozen=True)
class Reference:
    length: int
    passes: int
    index: int
    tape: str
    gap: int
    age: int

    def layout(self):
        reserve = PERIOD << (3*self.length + 24*(deadline(self.length)+3))
        tests = 2*reserve + 1
        pin = 1165 + 24732*tests
        contact = PERIOD*self.age
        relay = contact + 1085 + 80163*tests + 4203*reserve + 612
        return contact, pin, relay, relay+612


def plan(length):
    if length < 84 or length % 56 != 28:
        raise ValueError("expected 56u + 28 raw cells with positive u")
    u = length//56
    d = (u & -u).bit_length()-1
    odd = u >> d
    r = odd//2
    first = 112*u - 14*odd + 14*d + 45
    suffix = "1000" + U*((3*r+1)//2) + D + U*((r+1)//2)
    gap = 4194288*((1 << (42*u))-1) << (84*u)
    age = launch(3*first, suffix) - launch(0, raw(3*u, u, 0))
    return Reference(length, d+1, first, suffix, gap, age)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    p = plan(parser.parse_args().length)
    print("silent full generated passes", p.passes, "command", p.index)
    print("address", 3*p.index+1, "strobe bits", p.age.bit_length())
    print("reference tape", p.tape)
