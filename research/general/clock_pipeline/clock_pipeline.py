"""A chain of zero tests. Operands are supplied least significant digit first."""

from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research.general.clock_selector.clock_selector import (
    COMMAND, PACKET, PORTS, RECEIVER, checker, pulse, rewind,
)


@dataclass(frozen=True)
class Stage:
    selected: str
    fixed: str
    bound: int

    def layout(self):
        data = self.selected + self.fixed
        if set(data)-COMMAND.keys() or self.bound < 0:
            raise ValueError("invalid stage")
        base = 2695 + sum(954 if a == "-" else 2969 for a in data)
        idx = (base + 980 + 34*self.bound + 313) % 12
        e = idx % 3
        m = (-(idx+2*e)//3) % 4
        date = base + 998*e + 1095*m + 980 + 34*self.bound
        assert (date+313) % 12 == 0
        active = "".join("".join(COMMAND[c] for c in part)+"E"
                         for part in (self.selected, self.fixed))
        return active + "E"*e + "M"*m + "N", date


def instruction(fixed, selected):
    """Unary test weights generated from signed binary change words.

    Each word is a sign followed by the XORs of successive ordinary
    binary digits. Its first digit is unchanged. This translation only
    expands literals and appends constant turns, with no summation of
    the represented operand values.
    """
    def code(words):
        result = []
        bound = 0
        for word in words:
            if not word or word[0] not in "+-" or set(word[1:])-{"0", "1"}:
                raise ValueError("expected a signed change word such as +101")
            sign = word[0] == "+"
            tail = []
            limit = (1 << (len(word)-1))-1
            for i, bit in enumerate(word[1:]):
                if bit == "1":
                    result.append("-")
                result.append(("1" if sign else "0") * (1 << i))
                tail.append("-" if bit == "1" else "--")
            result.extend(reversed(tail))
            result.append(("0" if sign else "1") * limit)
            bound += limit
        return "".join(result), bound
    a, i = code(selected)
    b, j = code(fixed)
    return Stage(a, b, i+j)


def build(directory):
    exe = Path(directory) / "clock"
    run(["c++", "-std=c++17", "-O3", "-march=native", str(Path(__file__).with_name("packed.cpp")),
         "-o", str(exe)], check=True)
    return exe


def inverse(exe, word, width, drive, ticks):
    if exe is None:
        return rewind(word, width, drive, ticks)
    n = (width+7)//8
    pad = 8*n-width
    header = f"P {n} {ticks} {len(drive)} " + " ".join(map(str, drive)) + "\n"
    data = header.encode() + (word << pad).to_bytes(n, "big")
    row = run([exe], check=True, input=data, capture_output=True).stdout
    assert len(row) == n
    return int.from_bytes(row, "big") >> pad


@dataclass(frozen=True)
class Layout:
    data: int
    through: int
    tokens: tuple

    def row(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one input bit")
        return self.data | ((8+bit) << self.tokens[0][1])


def extend(exe, line, date, tape, width):
    """Install one arithmetic stage above an arbitrary prepared suffix."""
    word, length, phase = pulse(line, 0)
    stored = (phase+date) % 68 >= 34
    clock = RECEIVER[(phase + 34*(1-stored)) % 68]
    tape = inverse(exe, tape, width, checker(1), 7) | (21 << width)
    tape = inverse(exe, tape, width+6, checker(phase), date+306)
    tape |= (word << 392 | clock) << (width+6)
    width += 398 + length + 957
    return tape, width


def prepare(exe, stages, after=0):
    """Build one common placement for either bit and all branch choices."""
    if after < 0:
        raise ValueError("negative extension")
    plan = [stage.layout() for stage in stages]
    n = sum(date+313 for _, date in plan)
    count = n//12 + 1
    deadline = n + 312*count
    width = 456*count
    tape = PACKET[2] * (((1 << width)-1) // ((1 << 456)-1))
    at = n
    tokens = [(n, width+after+7)]
    for line, date in reversed(plan):
        tape, width = extend(exe, line, date, tape, width)
        at -= date+313
        tokens.append((at, width+after+7))
    size = 7+after
    alternating = sum(1 << i for i in range(size % 2, size, 2))
    west = inverse(exe, alternating, size, PORTS, deadline)
    return Layout((tape << size) | west, deadline+after, tuple(reversed(tokens)))


def replay(exe, layout, bit, edit=None):
    return packed(exe, layout.row(bit), layout.through, layout.tokens, edit, alarm=True)


def packed(exe, x, through, tokens, edit=None, alarm=False):
    """Replay a packed row and sample four cells at each requested ray."""
    if not tokens or min(k for _,k in tokens)<0 or max(t for t,_ in tokens)>through:
        raise ValueError("invalid probes")
    if edit is not None and edit not in range(len(tokens)):
        raise ValueError("no such token")
    size = max(x.bit_length(), max(k for _, k in tokens)+4)
    count = (size+63)//64
    requests = [(t, k, int(i == edit)) for i, (t, k) in enumerate(tokens)]
    mode = "R" if alarm else "S"
    header = f"{mode} {count} {through} {len(requests)}\n"
    header += "".join(f"{t} {k} {z}\n" for t, k, z in requests)
    data = header.encode() + x.to_bytes(count*8, "little")
    report = run([exe], check=True, capture_output=True, input=data).stdout.decode().splitlines()
    return tuple(tuple(int(s[2:]) for s in report if s[0] == kind) for kind in "BH")


def example():
    return [instruction(["+1"], ["+1"]), instruction(["+1"], ["-1"])]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--after", type=int, default=16)
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        engine = build(folder)
        layout = prepare(engine, example(), args.after)
        print("tick and site", [(t, i+t-layout.through-7) for t, i in layout.tokens],
              "through", layout.through, flush=True)
        for bit in range(2):
            for edit in (None, 1):
                print("input", bit, "edit", edit, "samples and hits",
                      replay(engine, layout, bit, edit), flush=True)
