"""Ordinary detectors for any table with phase-aligned unmarked appendants."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


def validate(p, mark):
    size = len(p.rules)
    if not 0 <= mark < size or any(len(rule) % size for i, rule in enumerate(p.rules)
                                   if i != mark):
        raise ValueError("invalid mark or unaligned length at an unmarked phase")


def routing(p, mark, residue):
    """No input bits. Compute all predecessor layers before installing the row."""
    validate(p, mark)
    size = len(p.rules)
    edges = [set((residue+i) % size for i, b in enumerate(rule) if b == "1")
             for rule in p.rules]
    reached = {mark}
    result = []
    for _ in range(size):
        result.append(reached)
        reached = {mark} | {i for i, children in enumerate(edges) if children & reached}
    return result


def diagram(p, mark, w):
    size = len(p.rules)
    layers = routing(p, mark, len(binary(w)) % size)
    return "".join(b if i % size in layer else "0"
                   for layer in layers for i, b in enumerate(w))


def board(p, mark, w):
    requested = "".join("0"+b+"0" for b in diagram(p, mark, w))
    saved = "".join(b+"0"+b for b in w)
    return ribbon.board(requested+saved)


def source(p, mark, w):
    """Generate complete queues directly through the number of phases."""
    count = phase = peak = 0
    for d in range(len(p.rules)):
        peak = max(peak, len(w))
        written = []
        for b in w:
            if b == "1":
                if phase == mark:
                    return count, d, peak
                written.append(p.rules[phase])
            count += 1
            phase = (phase+1) % len(p.rules)
        w = "".join(written)
    return None, None, peak


@dataclass(frozen=True)
class Result:
    backend: str
    tape: str
    patch: int
    command: int | None
    generation: int | None
    sign: int | None
    alarm: int | None
    peak: int
    through: int


def replay(p, mark, w, backend="auto"):
    """First scan all ordinary ticks. Verify against the actual source afterward."""
    x = board(p, mark, w)
    stride = 286*max(1, len(w))
    through = stride*len(p.rules)+40
    mode, rows = sample(x, [(t, -2, 20) for t in range(through+1)], backend)
    sign = next((t for t, r in enumerate(rows) if r[15:] == "11101"), None)
    alarm = next((t for t, r in enumerate(rows) if r[:4] == "0011"), None)
    command, depth, peak = source(p, mark, w)
    if (sign is None) != (command is None) or alarm != (None if sign is None else sign+29):
        raise AssertionError(("detector", p, mark, w, sign, alarm, command))
    if sign is not None:
        k, residue = divmod(sign-11, 286)
        if residue or sign//stride != depth or w[k % len(w)] != "1":
            raise AssertionError(("wrong generation or initial ancestor", p, mark, w, sign, depth))
    for i, b in enumerate(diagram(p, mark, w)):
        if rows[11+286*i][15:] != "1110"+b:
            raise AssertionError(("wrong physical pin", i))
        if b == "1":
            break
    return Result(mode, w, len(x.data), command, depth, sign, alarm, peak, through)


def chain(depth):
    """Phase zero grows forever. Phase one starts a chain to the mark."""
    if depth < 1:
        raise ValueError("positive depth required")
    size = depth+2
    def seed(i):
        return "0"*i+"1"+"0"*(size-i-1)
    p = Program((seed(0)*2,)+tuple(seed(i+1) for i in range(1, size-1))+("1",))
    return p, size-1, "11"+"0"*depth, seed(0)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?")
    parser.add_argument("--rules", help="comma-separated binary appendants")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--chain", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.rules is not None:
        print(replay(Program(tuple(args.rules.split(","))), args.mark, args.tape or "", args.backend))
    else:
        table, final, yes, no = chain(args.chain)
        print(replay(table, final, yes, args.backend))
        print(replay(table, final, no, args.backend))
