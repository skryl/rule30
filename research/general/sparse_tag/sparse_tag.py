"""All finite inputs of a nonregular, decidable marked cyclic tag system."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.balance import hidden_tile_balance as balance
from research.general.rule30.rule30 import Program, binary

U, D, E = "1000000", "0100000", "0001000"
PROGRAM = Program(("", D, "", "", "", "", "", U, D, "", E, "", "", ""))
OFFSET = {"U": 0, "D": 1, "E": 3}
LETTER = {1: "D", 7: "U", 8: "D", 10: "E"}
INVERT = str.maketrans("01", "10")


def frame(letter):
    i = {"U": 7, "D": 1, "E": 10}[letter]
    return "0"*i+"1"+"0"*(13-i)


def write(letters):
    return "".join(frame(x) for x in letters)


def guide(x, initial):
    """One parity bit directs a stream of independent signed contributions."""
    flip = False
    out = []
    for letter in reversed(x):
        out.append("1" if flip else "0")
        flip ^= letter == "D"
    if flip:
        initial = initial.translate(INVERT)
    return initial + "".join(reversed(out))


def routed(x):
    return guide(x, "0")


def fields(w):
    """The same disjoint lists of signs as SparseTag.questions in Lean."""
    binary(w)
    rows = ["1"+b for b in w[3::14]]
    line = "".join(LETTER[i % 14] for i, b in enumerate(w) if b == "1" and i % 14 in LETTER)
    q = len(w) % 14
    if q % 7:
        for letter in line:
            j = (3-q) % 14
            if j < 7:
                rows.append("1"+str(int(OFFSET[letter] == j)))
            q = (q+7) % 14
    elif "E" in line:
        x, *middle, last = line.split("E")
        rows.append(guide(x, ("1" if q == 0 else "") + 2*routed(last)))
        rows.extend(map(routed, middle))
    return tuple(rows)


def packets(w):
    """Compute local pair XORs without deciding a comparison or running the queue."""
    return "".join(map(balance.pairs, fields(w)))


def encode(w):
    return balance.install(packets(w))


@dataclass(frozen=True)
class Source:
    mark: int | None
    rounds: tuple
    end: str


def deadline(n):
    """Exclusive upper bound on the first source mark, measured in commands."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative tape length")
    return n + 7*n*(1 + max(1, n.bit_length()))


def source(w):
    """Check every source command independently, to a mark, drain or exact cycle."""
    q = binary(w)
    phase = step = 0
    seen = set()
    rounds = []
    while q and (phase, q) not in seen:
        seen.add((phase, q))
        rounds.append((step, phase, q))
        for j, (phase, tape) in enumerate(PROGRAM.states(q, len(q), phase)):
            if j == len(q):
                break
            if phase == 3 and tape.startswith("1"):
                return Source(step+j, tuple(rounds), "mark")
        if j != len(q):
            raise AssertionError((step, phase, q))
        step += j
        q = tape
    return Source(None, tuple(rounds), "cycle" if q else "drain")


def replay(w, backend="auto"):
    """Run a single Rule 30 orbit and compare against the independent tag run."""
    device, result = balance.replay(packets(w), backend=backend)
    trace = source(w)
    if bool(result.hits) != (trace.mark is not None):
        raise AssertionError((w, result, trace))
    return trace, device, result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", help="literal binary tape by default")
    cli.add_argument("--letters", action="store_true",
                     help="use 14-command frames to write the chosen U/D/E sequence")
    cli.add_argument("--orbit", action="store_true",
                     help="also replay the full Rule 30 cone, expensive for long records")
    cli.add_argument("--backend", default="auto", choices=("auto", "scalar", "avx2", "avx512", "python"))
    args = cli.parse_args()
    if args.letters and set(args.input)-set(OFFSET):
        cli.error("expected only U, D and E")
    w = write(args.input) if args.letters else binary(args.input)
    trace = source(w)
    print("input", w)
    for start, phase, q in trace.rounds:
        print(f"{start:6}   phase {phase:2}   {q}")
    print("source", trace.end, trace.mark)
    data = packets(w)
    tick = 1224 + 7140*len(data) + 1326*data.count("1")
    print("fields", fields(w))
    print("packets", len(data), "first tick by theorem", tick if 2*data.count("1") < len(data) else None)
    if args.orbit:
        _, device, result = replay(w, args.backend)
        print(device, "first observed", next(iter(result.hits), None), "cutoff", result.cutoff)


if __name__ == "__main__":
    main()
