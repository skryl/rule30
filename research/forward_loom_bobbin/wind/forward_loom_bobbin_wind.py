"""Two phase orders on one literal finite Bobbin source installation."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.duet.forward_loom_bobbin_duet import Machine


class Run(NamedTuple):
    cells: int
    sweeps: int
    command: int
    count43: int
    count34: int
    total: int


def install(machine, w, n):
    if n < 0 or set(w)-set("01234"):
        raise ValueError("expected a residue word and nonnegative n")
    schedule = "43"+"4343"*n
    front = machine.route("4"+schedule[:-1], schedule, 0)
    data = machine.leaf(w)
    stock = machine.copies(data, 5**len(schedule))
    return machine.join(front, stock, machine.leaf("33330"), stock,
                        machine.leaf("00003"))


def trial(machine, w, branch, n):
    """Count only the descendants of one copy of the original word."""
    z = machine.leaf(w)
    for q in branch+"4343"*n:
        z = machine.sweep(int(q), z)
    return machine.length[z]


def run(w, n):
    m = Machine()
    node = install(m, w, n)
    size = m.length[node]
    # The packed X/Y prefix installs all the residues after two sweeps.
    t, width, p = 60*size+31, 10*size+3, 4
    for _ in range(2+4*n):
        t += width
        width = 5*m.length[node]-4*m.threes[node]
        node, p = m.sweep(p, node), (p+m.threes[node]) % 5
    a = trial(m, w, "43", n)
    b = trial(m, w, "34", n)
    if set(w)-{"3"} and max(a, b) < 2**n:
        raise AssertionError("growth")
    if a+b > m.length[node]:
        raise AssertionError("both trials")
    return Run(30*size+16, 4+4*n, t, a, b, m.length[node])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("residues", nargs="?", default="33330")
    p.add_argument("--rounds", type=int, default=1)
    a = p.parse_args()
    print(run(a.residues, a.rounds))


if __name__ == "__main__":
    main()
