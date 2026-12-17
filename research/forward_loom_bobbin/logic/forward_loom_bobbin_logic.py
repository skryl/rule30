"""Independent X/Y records and interacting gates on Bobbin's five cyclic tag rules.

The source traces use the repository CTS interpreter. Physical dates are
closed-form predictions under the Lean-verified moving reader.
"""
from argparse import ArgumentParser
from itertools import product

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.forward_loom_bobbin.overview.forward_loom_bobbin import P, TABLE, X, Y, Z
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(TABLE)
STROBE = Board(0, header(PROGRAM)).P


def tape(bits):
    return "".join(Y if b == "1" else X for b in binary(bits))


def prepare(layout, bits):
    """Replace A and B by five-bit X/Y records, preserving all literal context."""
    if len(bits) != 2 or layout.count("A") != 1 or layout.count("B") != 1:
        raise ValueError("expected two input bits and one each of A and B")
    a, b = (tape(x) for x in bits)
    return binary(layout.replace("A", a).replace("B", b))


def visit(w, k, data):
    """Tick of the current command. Requires a genuine k-th queue."""
    return STROBE*(launch(3*k, data)-launch(0, w))


def tap(w, k, data):
    """Predict the moving read from the parity at the next clearance."""
    if data[:5] not in (X, Y):
        raise ValueError("expected X or Y at the head")
    age = launch(3*k, data)
    period = 1 << (3*k+4)
    first = (age//period+1)*period
    return STROBE*(first-launch(0, w)), (first//period) % 2


def memory(bits, passes):
    """List the decoded head bits in physical read order."""
    if not bits or passes < 0:
        raise ValueError("nonempty input and nonnegative pass count required")
    w = tape(bits)
    steps = 5*passes*len(bits)
    seen = []
    for i, (_, data) in enumerate(PROGRAM.states(w, steps)):
        if i % 5 == 0 and i < steps:
            seen.append(tap(w, i, data))
    return seen


def logic(bits):
    w = prepare("A1011B0", bits)
    queue = [data for _, data in PROGRAM.states(w, 86)]
    date, bit = tap(w, 83, queue[83])
    if not (visit(w, 83, queue[83]) < date < visit(w, 86, queue[86])):
        raise AssertionError("bad temporal order")
    if queue[86] != "000"+Y+(P if bit else Z):
        raise AssertionError("the two commands did not use the record")
    return queue, date, bit


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--bits", default="0110", help="arbitrary nonempty memory pattern")
    args = cli.parse_args()
    print("three passes:", "".join(str(v) for _, v in memory(args.bits, 3)))
    print("AB  NAND empty   NOR at 80    at 83        tap   appended by 86")
    for a, b in product("01", repeat=2):
        bits = a+b
        states = list(PROGRAM.states(prepare("AB0", bits), 33))
        if states[-1][1]:
            assert states[5] == states[0]
            empty = "loop at 5"
        else:
            empty = str(len(states)-1)
        q, _, value = logic(bits)
        print(f"{bits}  {empty:11}  {q[80]}    {q[83]}    {value}    {q[86][-5:]}")


if __name__ == "__main__":
    main()
