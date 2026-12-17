"""Program moving Queue taps through genuine two-command writes."""
from itertools import product

from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.rewrite.queue_veto_rewrite import ANCHOR, reference
from research.general.rule30.rule30 import Program, Row, binary


PROGRAM = Program(("0", "1"))


def pairs(word):
    return "".join("01" if b == "1" else "10" for b in binary(word))


def body(word):
    return sum((1+int(x)) << i for i, x in enumerate(word))


def age(k, word):
    return (2*body(word)+5) << k


def schedule(word):
    """Return ordinary tick indices on the common moving carrier."""
    n = len(word)
    start = pairs(word)
    states = list(PROGRAM.states(start, 2*n))
    if states[-1] != (0, word) or len(states) != 2*n+1:
        raise AssertionError("generation")
    ticks = [2*(age(k, tape)-(1 << (2*n)))
             for k, (_, tape) in enumerate(states)]
    for k, (phase, tape) in enumerate(states[:-1]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        cost = ((1 if high else 3) << k) + (body(emit) << (k+1+len(tape)))
        if ticks[k+1] != ticks[k]+2*cost:
            raise AssertionError("Binary duration")
        if k % 2 == 0 and tape != start[k:]+word[:k//2]:
            raise AssertionError("pending pair")
    return ticks


def installation(t, backend):
    """Extract precisely the finite patch of the common 533-period wall."""
    west = -3-t-41*(13-(9+t) % 13)
    _, (bits,) = sample(ANCHOR, [(t, west+1+t, -west)], backend)
    return Row(bits, west+1, wall(0), "0")


def survey(n, backend="auto"):
    """Reconstruct the tap polarities independently, then replay each input."""
    if n < 1:
        raise ValueError("expected positive width")
    k = 2*n
    sites = tuple(reference(k+i, backend) for i in range(n))
    prefixes = ["".join(x) for j in range(n) for x in product("01", repeat=j)]
    queries = []
    for p in prefixes:
        r = k+len(p)+1
        t = 2*((age(k, p+"0")-(1 << k)) % (1 << (r+1)))
        queries.append((t, t+sites[len(p)], 1))
    queries, prefixes = zip(*sorted(zip(queries, prefixes)))
    mode, samples = sample(ANCHOR, queries, backend)
    bias = dict(zip(prefixes, samples))
    results = {}
    for flags in product("01", repeat=n):
        data = ""
        for b in flags:
            data += str(int(b) ^ int(bias[data]))
        ts = schedule(data)
        row = installation(ts[0], backend)
        date = ts[-1]-ts[0]
        _, cells = sample(row, [(date, date+s, 1) for s in sites], backend)
        if tuple(cells) != flags or data in results:
            raise AssertionError("wrong output or duplicate payload")
        results[data] = ("".join(cells), date)
    return mode, sites, results


if __name__ == "__main__":
    for width in range(1, 5):
        engine, taps, table = survey(width)
        print(engine, taps)
        print(sorted(table.items()))
