"""Intervene once on the generated part of a Spool run.

At the contact with 2*q+1 symbols left, toggle the physical tap holding
the final symbol. Use the same observer and scheduler before and after.
This is a controlled edit, not an autonomous source instruction.
"""

from argparse import ArgumentParser

from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.compass_queue.flare_spool.compass_queue_flare_spool import PROGRAM, Reading, install, read, seed, windows
from research.general.orbits.orbits import sample


def change(n, q):
    if natural(q) > natural(n):
        raise ValueError("expected 0 <= q <= n")
    r = 2*n+2-q
    return 2*r-1, (35+572*r, 10+286*q)


def replay(n, last, q, *, backend="auto"):
    word = seed(n, last)
    k = len(word)
    j, pin = change(n, q)
    queries = windows(k)
    runner, bits = sample(install(word), queries, backend, flip=pin)
    d = {(t, x): int(b) for (t, x, _), b in zip(queries, bits)}
    # sample returns pre-edit bits on the edit tick. Expose the edited
    # cell to read(), exactly as in Spool.Toggle.test.
    assert d[pin] == int(last)
    d[pin] ^= 1

    events = read(k, d)
    clock = "".join(str(d[t, 2]) for t in range(51+572*(k+3)))
    first = first_end(clock, "00")
    assert events[j].tape == "00"*q+str(d[pin])
    assert (events[j].tick, events[j].site) == pin
    assert events[2*k-1].site == 10 and events[2*k-1].raw == d[pin]
    if q:
        assert events[2*k-2].site == 21 and events[2*k-2].raw == int(last)
    # Validate against independent cyclic-tag runs only after observation.
    old = list(PROGRAM.states(word, j))
    new = list(PROGRAM.states(seed(n, str(1-int(last))), 2*(k+3)-1))
    assert old[-1] == (1, "00"*q+last)
    assert [(e.phase, e.tape) for e in events] == old[:j]+new[j:]
    assert first == (None if last == "0" else 50+572*k)
    ref = (BEAT*(len(clock)//11+1))[:len(clock)]
    assert clock[:first] == ref[:first]
    if first is not None:
        assert first == events[-1].tick and ref[first] == "1"
    return Reading(runner, events, clock, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("last", choices=("0", "1"))
    parser.add_argument("q", type=int, help="number of zero pairs before the edited bit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    r = replay(args.n, args.last, args.q, backend=args.backend)
    cut, target = change(args.n, args.q)
    print(r.runner, seed(args.n, args.last), "flip at (tick, site)", target)
    print("command tick phase site raw tape")
    for i, e in enumerate(r.contacts):
        print(i, e.tick, e.phase, e.site, e.raw, e.tape or "ε",
              "<-- flip" if i == cut else "")
    print("first 00 at site 2", r.first)
