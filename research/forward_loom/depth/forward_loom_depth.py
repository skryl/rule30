"""Length-only strobe for the delayed generated launch on paired U runs."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import record
from research.forward_loom.phase.forward_loom_phase import GAP, PERIOD
from research.general.sparse_tag.sparse_tag import E, U, deadline, write


@dataclass(frozen=True)
class Plan:
    reference: int
    rounds: int
    core: int
    index: int
    payload: str
    gap: int
    age: int

    def layout(self, length, polarity):
        if polarity not in (0, 1):
            raise ValueError("invalid reference polarity")
        t = PERIOD*self.age
        reserve = max(PERIOD << (3*length+24*(deadline(length)+3)), t)
        r = 2*reserve + 4*(length//14) + 1
        g = length//14 + int(not polarity)
        k = 2*(length//14) + reserve
        pin = 1165 + 24732*r + 288*g
        edge = t + 1085 + 80163*r + 954*g + 4203*k + 612
        return t, pin, edge


def raw(m, n, bit):
    if min(m, n) < 0 or bit not in (0, 1):
        raise ValueError("expected two nonnegative run lengths and a bit")
    return write("U"*m + "DE"[bit] + "U"*n + "E")


def script(w):
    """Read only one U position per nonterminal input frame."""
    return record("U" + "".join("UD"[w[i] == "0"] for i in range(7, len(w)-14, 14)))


def plan(length):
    if length < 28 or length % 14:
        raise ValueError("expected at least two complete frames")
    m = (length+27)//28-1
    d = ((m+1) & -(m+1)).bit_length()-1
    c = ((m+1) >> d)-1
    index = 28*(m+1) + 28*(m-c) + 7*c + 3
    payload = "1000" + U*c + E + U*(c//2)
    gap = GAP << (42*m)
    age = launch(3*index, payload)-launch(0, raw(m, m, 1))
    return Plan(m, d, c, index, payload, gap, age)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    word = raw(args.m, args.n, 0)
    p = plan(len(word))
    print("reference", p.reference, "full generated passes", p.rounds)
    print("reference marked command", p.index, "strobe bits", p.age.bit_length())
    print("physical script before guard", script(word))
