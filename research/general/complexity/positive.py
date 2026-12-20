"""Unsigned projection from Boolean formulas to one raw Rule 30 bit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.lamp_stop.quint_formula import parse, PAIR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# For each desired cycle, use columns for x=1, x=0 and unconditional.
# Every X is the same raw input, including in the second column.
PATTERNS = (
    ("XX0XX", "001X101X0XX1", "11011"),
    ("0X00XX00X0", "0X1X01XX", "101"),
    ("00X0X0X0X0", "0XX101XX", "011011"),
    ("000X00XX0X", "001X00XX001X", "100111"),
    ("000X0X0X0X", "X0XX101X", "1110010"),
    ("0000XX0XX0", "00X1001X00XX", "0001001"),
)


def emit(f, q=0, neg=True):
    if f[0] == "neg":
        yield from emit(f[1], q, not neg)
        return
    if f[0] == "atom":
        for bit in PATTERNS[q][int(neg)]:
            yield f[1] if bit == "X" else int(bit)
        return
    if f[0] == "both":
        i, j = PAIR[q ^ neg]
        for child, k in ((f[1], i), (f[2], j), (f[1], i ^ 1), (f[2], j ^ 1)):
            yield from emit(child, k, False)
    elif f[0] != "zero":
        raise ValueError("unknown formula node")
    if neg:
        yield from map(int, PATTERNS[q][2])


@dataclass(frozen=True)
class Plan:
    pins: tuple[str | int, ...]

    @property
    def tick(self):
        return 12+finger.TICKS*len(self.pins)

    @property
    def site(self):
        return self.tick-35-finger.WIDTH*len(self.pins)

    def positions(self):
        return {-(36+finger.PIN+finger.WIDTH*j): s for j, s in enumerate(self.pins)
                if isinstance(s, str)}

    def commands(self, high):
        return "".join(str(int(s in high) if isinstance(s, str) else s) for s in self.pins)

    def row(self, high):
        return finger.install(self.commands(high))

    def predict(self, high, backend="auto"):
        name, [bit] = sample(self.row(high), [(self.tick, self.site, 1)], backend)
        return name, int(bit)

    def check(self, high):
        i = 2
        for bit in self.commands(high):
            i = finger.UPDATE[int(bit)][i]
        return int(i == 2)


def prefixes(bits, count, backend="auto"):
    """Read every prefix on one orbit. Unwritten commands default to low."""
    if count < 0:
        raise ValueError("negative command count")
    start = finger.install(bits)
    initial = Row(start.data, start.start, finger.BLOCKS[0], "0")
    windows = [(12+6780*j, -23-2806*j, 1) for j in range(count+1)]
    used, out = sample(initial, windows, backend)
    return used, "".join(out)


def compile_formula(source):
    return Plan(tuple(emit(parse(source))))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("expression", help="atoms, 0, 1, ~, & and |")
    ap.add_argument("--high", nargs="*", default=[])
    ap.add_argument("--size", action="store_true")
    args = ap.parse_args()
    plan = compile_formula(args.expression)
    print(len(plan.pins), "commands,", len(plan.positions()), "input cells,",
          "tick", plan.tick, "site", plan.site)
    if args.size:
        return
    used, answer = plan.predict(set(args.high))
    print(used, "raw result", answer)
    if answer != plan.check(set(args.high)):
        raise AssertionError("unexpected orbit result")


if __name__ == "__main__":
    main()
