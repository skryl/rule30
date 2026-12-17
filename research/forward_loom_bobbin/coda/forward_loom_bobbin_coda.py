"""Counter exit with a cubic clock and synchronized reset suffixes.

Read the regenerated frame literally. Count the passive delayed
payload using its adjacent digit pairs. All decoder packets are
checked on both histories. The reset histories are replayed on
the two actual decoder remnants before any suffix is accepted.
"""
from argparse import ArgumentParser
from functools import cache

from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import HIGH, LOW, WIDTH, frame
from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import natural
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import bead
from research.forward_loom_bobbin.exit.forward_loom_bobbin_exit import (
    PATH, Profile, Row, Trace, child, packets, residual,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import sides, suffix

# Found by beam search retaining 128 distinct words per depth.
# The score was five times the next length plus the current length.
# The shorter path can be padded with any phases after erasure.
ERASE = (
    "332211313200020223244223133430220430232234332034310431134010011320112104120220",
    "041334234434222131044030114132343330132340212123113020320114111103220210324000011210",
)
TIME = max(map(len, ERASE))


def route(a):
    return tuple(map(int, ERASE[a].ljust(TIME, "4")))


def program(x, y, verify=False):
    """Build the two suffixes, then count their neutral packet banks."""
    banks = packets()
    result = Profile.of(())
    for a, word in enumerate((x, y)):
        path = route(a)
        if path[0] != PATH[a][-1]:
            raise AssertionError("wrong starting phase for cleanup")
        target = scan(0, word)
        w = residual(a)
        u = suffix(path, w, target)
        if len(u) > 60*((TIME+1)//2)**3+5*len(target.ones):
            raise AssertionError("excessive reset size")
        if verify:
            p, z = path[0], w+u
            for q in path:
                if p != q:
                    raise AssertionError("wrong cleanup phase")
                p, z = send(p, z)
            if (p, z) != target:
                raise AssertionError("wrong continuation")
        result = result.join(Profile.of(u).encode(banks[a]))
    return result


def spans(s, t, payload):
    """Lengths of binary children at all stages preceding delivery."""
    left, right = sides(s, t)
    d = len(s)-2
    length = sum(payload.counts().values())
    drift = bead(d)[1]
    padding = sum(count*((b-a-drift) % 5) for (a, b), count in payload.edges.items())
    if length:
        padding += (payload.first-2-4-drift) % 5
        padding += (4-payload.last+2) % 5
    for i, (p, q) in enumerate(zip(s, t)):
        ones = padding+length*(drift-bead(max(d-i, 0))[1])
        # At the last sweep the ones have become shifts (length 1).
        body = 5*length+(ones if i == d+1 else 5*ones)
        yield Profile.of(left).span()+body+Profile.of(right).span()
        r, left = send(p, left)
        if r != (1 if i == d else 4):
            raise AssertionError("incorrect payload phase")
        z, right = send(r, right)
        if z != q:
            raise AssertionError("incorrect controller exit phase")
    if left or right:
        raise AssertionError("the timing words have surviving digits")


@cache
def clock(rounds, x, y, verify=False):
    natural(rounds)
    if not rounds:
        raise ValueError("expected positive rounds")
    s = tuple(PHASES)*rounds+(1,)
    t = s[1:]+(4,)
    return tuple(spans(s, t, program(x, y, verify)))


def replay(rounds, x, y, a, verify=False):
    if not isinstance(a, int) or a not in (0, 1):
        raise ValueError("expected one high input bit")
    lengths = clock(rounds, x, y, verify)
    w = frame(f"{a}1")
    cells = len(w)+lengths[0]
    rows = []
    t = cells
    w = child(0, w)
    for m, size in enumerate(lengths[1:], start=1):
        i = m % 4
        if len(w) != WIDTH or t % 5 != (1 if m == 4*rounds else PHASES[i]):
            raise AssertionError("counter clock mismatch")
        pair = w[HIGH[i]]+w[LOW[i]]
        if int(pair, 2) != (2*a+m) % 4:
            raise AssertionError("wrong counter value")
        rows.append(Row(t, pair, t+HIGH[i], (t+HIGH[i]) % 5))
        w = child(t % 5, w)
        t += WIDTH+size
    if t % 5 != 4:
        raise AssertionError("wrong decoder phase")
    return Trace(cells, tuple(rows), TIME, (x, y)[a])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int)
    parser.add_argument("zero", nargs="?", default="10000")
    parser.add_argument("one", nargs="?", default="")
    parser.add_argument("--verify", action="store_true",
                        help="also evolve both full cleanup suffixes sweep by sweep")
    args = parser.parse_args()
    for bit in range(2):
        run = replay(args.rounds, args.zero, args.one, bit, args.verify)
        print(f"Input {bit}1, {run.cells} initial cells")
        print(" ".join(r.pair for r in run.rows))
        print("Final high command", run.rows[-1].high_command)
        print("Cleanup sweeps", run.cleanup)
        print("Selected FIFO", scan(0, run.target))
