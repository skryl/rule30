"""Read retained high copies with the one-column Diagonal state machine.

The external replay evaluates the clock and projects a return at the
proven speed. It does not simulate a physical wire.
"""
from argparse import ArgumentParser
from random import Random

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import advance
from research.track.landing.track_landing import PITCH, Window
from research.track.uniform.track_uniform import visits


def receive(dates, *, tolerant=True):
    """First latching index, or None. Silence leaves the state alone."""
    previous = -1
    state = 0
    for i, date in enumerate(dates):
        if date < 0 or date <= previous:
            raise ValueError("invalid or unordered pulse")
        previous = date
        state = advance(date % 35, state, True, stutter=tolerant)
        if state == 3:
            return i
    return None


def retained(payload, word, commands, keep):
    """Produce one projected date for each retained high.

    Any site in a copy's interval gives the right phase. Use the western
    bound without computing the expensive exact ray offset.
    """
    for c in visits(payload, word, commands):
        if c.head == "1":
            w = Window(c)
            choices = sorted(set(keep(c.command)))
            if not choices:
                raise ValueError(f"lost all copies at command {c.command}")
            for slot in choices:
                copy = w.copy(slot)
                yield c.command, copy.arrival(copy.west)


def decisions(payload, word, commands, keep):
    seq = list(retained(payload, word, commands, keep))
    def first(tolerant):
        i = receive((t for _, t in seq), tolerant=tolerant)
        return seq[i][0] if i is not None else None
    return first(False), first(True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--commands", type=int, default=320)
    ap.add_argument("--seed", type=int, default=30)
    opts = ap.parse_args()
    rng = Random(opts.seed)
    for label, select in (
        ("One per high", lambda _: [rng.randrange(PITCH)]),
        ("Random subsets", lambda _: rng.sample(range(PITCH), rng.randint(1, PITCH))),
        ("Every copy", lambda _: range(PITCH)),
    ):
        standard, echo = decisions(opts.payload, opts.word, opts.commands, select)
        print(f"{label}   standard={standard}   duplicate-tolerant={echo}")


if __name__ == "__main__":
    main()
