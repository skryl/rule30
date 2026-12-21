"""Compile a weighted formula threshold to one stationary Rule 30 alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_weight as weight
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_receiver import PINS
from research.general.complexity import positive
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Quota:
    panel: alarm.Panel
    pins: tuple[str, ...]

    def assign(self, values):
        bits = []
        for p in self.pins:
            if values[p] not in (0, 1):
                raise ValueError(f"expected Boolean input for {p}")
            bits.append(str(int(values[p])))
        return "".join(bits)

    def row(self, values):
        return self.panel.load(self.assign(values))

    def watch(self, values, *, backend="auto", extra=0):
        """Check sites 0..14 on every tick through the cutoff and any extra ticks."""
        return self.panel.watch(self.assign(values), backend=backend, extra=extra)


    def payload(self, values, tick, *, backend="auto"):
        """At the first alarm, read all sixteen maps of negative excess modulo four."""
        engine, (word,) = sample(self.row(values), [(tick, 2012, 25)], backend)
        return engine, tuple(int(word[24-i]) for i in PINS)


def station(terms, threshold):
    """Construct the open receiver from zero-to-five pulse multiples."""
    if not isinstance(threshold, int) or threshold < 0:
        raise ValueError("threshold must be a nonnegative integer")
    # The constant true term ensures every out-of-range threshold is false.
    blocks = [weight.finger.START, weight.block("+2")*5]
    capacity = 1
    pins = []
    positions = []
    fee = 762*5
    cursor = 36+5*12940
    for source, w in terms:
        if not isinstance(w, int) or w < 0:
            raise ValueError("expected nonnegative integer weights")
        f = ("neg", positive.parse(source))
        capacity += w
        for cycle in (0, 1):
            if cycle == 1:
                blocks.append(weight.block("+2")*(5*w))
                fee += 762*5*w
                cursor += 12940*5*w
            for p in positive.emit(f, cycle, True):
                if isinstance(p, str):
                    pins.append(p)
                    positions.append(cursor+weight.finger.PIN)
                    p = 0
                blocks.append(weight.block(str(p)))
                fee += 565
                cursor += 9586

    boundary = 16+fee+5*max(0, capacity-threshold)
    pad = 20+13*boundary % 20
    epochs = (boundary+3*pad-40)//20
    if boundary+3*pad != 20*epochs+40:
        raise RuntimeError("clock alignment failed")
    wall = cursor+276+56*pad
    extent = wall+100344+168*(4*epochs+8+capacity)
    anchor = wall+25282-alarm.LEFT
    supply = alarm.chain(0)+"0000"*pad+alarm.rotor.scan.MEDIUM.front+"1"
    blocks.extend(weight.finger.PHASE[int(tile)] for tile in supply)
    prefix = "".join(blocks)
    if len(prefix) != wall+18844:
        raise RuntimeError("bad receiver location")
    need = extent+1-len(prefix)
    bits = prefix+(weight.finger.PHASE[0]*((need+13)//14))[:need]
    sites = tuple(anchor-j for j in positions)
    blank = Row(bits[::-1], anchor-extent)
    if any(blank[z] for z in sites):
        raise RuntimeError("nonzero unassigned pin")
    return Quota(alarm.Panel(65470+672*epochs, blank, sites), tuple(pins))


def compile_terms(terms, threshold):
    """Prepare the permanent guard before seeing any input."""
    source = station(terms, threshold)
    return Quota(alarm.guard(source.panel), source.pins)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--threshold", type=int, default=2)
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--payload", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    terms = args.term or (("x", 1), ("y", 2))
    values = args.bit or (("x", 0), ("y", 1))
    layout = compile_terms(((s, int(w)) for s, w in terms), args.threshold)
    assignment = {x: int(v) for x, v in values}
    engine, when = layout.watch(assignment, backend=args.backend, extra=args.extra)
    print(engine, "input copies", len(layout.pins), "cutoff", layout.panel.cutoff)
    print("detector", alarm.BELL, "at sites 0..14", "first hit", when)
    if args.payload and when is not None:
        print("truth bits", "".join(map(str, layout.payload(assignment, when, backend=args.backend)[1])))


if __name__ == "__main__":
    main()
