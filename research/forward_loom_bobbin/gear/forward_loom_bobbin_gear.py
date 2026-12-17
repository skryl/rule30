"""Repeated two-input gates in the original five-phase binary queue.

The optional intervention clears one generated AND bit when it reaches
the queue head. Every later command executes the unmodified table.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, Y
from research.general.rule30.rule30 import binary

# The high residues that issue the row-zero plate, in command order.
PLATE = (
    "343434134131312010212402412111241241124101210011412334134343232323434"
    "323234322301001201210144111221330404013122323013440121240011101240120"
    "124112124410212323013432323432123340400101234113222402244300404123343"
    "240440232441211012114141014101214101241010124101214401222324240243434"
    "040422301124124101012123430121241212101001140402301340122440434043312"
    "102321113434113323432323432132244401012412230123413224024240124100211"
    "223121223413343413323434334334341311233340303040401013040002323013232"
    "323001222403010121002334404301041223230230341343411232131322440112411"
    "00134123004444012100124414121121012100134340234040404343434040"
)
SITES = (5147, 5162, 5164, 5144, 5158, 5209, 5187, 5146,
         5148, 5182, 5204, 5156, 5141, 5248, 5268, 5153)
PHASES = 0, 4, 2, 0


def plates():
    data = ["".join(TABLE[int(r)] for r in PLATE)]
    for p in PHASES[:3]:
        data.append("".join(TABLE[(p+j) % 5] for j, c in enumerate(data[-1])
                            if c == "1"))
    return tuple(data)


W = plates()


def frame(pair):
    """Install B at 5147 and its complement at 15362 after setting A."""
    a, b = binary(pair)
    d, e = W[0]+W[3], W[2]+W[1]
    blank = Y*1029
    front, back = (blank, d+e) if a == "0" else (d, e+blank)
    cells = list(front+"00000"+back+"00000")
    cells[5147] = b
    cells[15362] = "1" if b == "0" else "0"
    return "".join(cells)


def seed(bits):
    z = binary(bits)
    if len(z) % 2:
        raise ValueError("expected pairs of bits")
    return "".join(frame(z[i:i+2]) for i in range(0, len(z), 2))+W[0]+W[3]+W[2]


class Reading(NamedTuple):
    tick: int
    pins: str
    gates: tuple[str, ...]


def sweep(q, t, edit=None):
    """One source command per pop, with the intervention indexed from t."""
    for i in range(len(q)):
        bit = q.popleft()
        if i == edit:
            if bit != "1":
                raise ValueError("expected a high AND to erase")
            bit = "0"
        if bit == "1":
            q.extend(TABLE[t % 5])
        t += 1
    return t


def rows(bits, passes=3, erase=None):
    """Inspect successive B pins and the freshly issued gate words.

    erase=(k,j) clears the generated AND in pass k at pair j, both
    numbered from zero. Readings are taken just before any edit.
    """
    q = deque(seed(bits))
    n = len(binary(bits))//2
    if passes < 0 or (erase is not None and
                      not (0 <= erase[0] < passes and 0 <= erase[1] < n)):
        raise ValueError("expected nonnegative passes and a valid edit")
    t = 0
    for k in range(passes):
        edited = erase is not None and k > erase[0]
        width = 15360 if k else 15365
        src = "".join(q)
        pins = "".join(src[j*width+5147-(5 if edited and j > erase[1] else 0)]
                       for j in range(n))
        t = sweep(q, t)
        word = "".join(q)
        gates = []
        for j in range(n):
            d = j*15360-(5 if edited and j > erase[1] else 0)
            gates.append("".join(word[d+i] for i in SITES))
        yield Reading(t, pins, tuple(gates))
        pos = (erase[1]*15360+SITES[1]
               if erase is not None and erase[0] == k else None)
        t = sweep(q, t, pos)
        t = sweep(q, t)
        t = sweep(q, t)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="00011011")
    p.add_argument("--passes", type=int, default=3)
    p.add_argument("--erase", type=int, nargs=2, metavar=("PASS", "PAIR"))
    args = p.parse_args()
    for t, pins, gates in rows(args.bits, args.passes, args.erase):
        print("command", t, "B", pins, "AND", "".join(x[1] for x in gates),
              "OR", "".join(x[7] for x in gates), "all", *gates)


if __name__ == "__main__":
    main()
