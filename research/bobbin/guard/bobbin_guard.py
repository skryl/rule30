"""Symbolic replay of off-schedule launches on a fixed five-phase board."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.board.bobbin_board import load
from research.bobbin.lace.bobbin_lace import TABLE, pass_once
from research.bobbin.lace_mark.bobbin_lace_mark import advance, body, date
from research.general.rule30.rule30 import binary


RATE = 1 << 16
SEED = load("1", "0")
EPOCH = date(0, SEED) // RATE
RAW_LENGTH = sum(map(len, TABLE))


def echoes(tape, extra):
    """Count earlier copies through the indicated additional tap rank."""
    if extra < 0:
        raise ValueError("negative rank offset")
    return (body(binary(tape))+2) >> extra


def decode(tick):
    """Invert the date, including the fixed host's initial age and length bound."""
    if tick < RATE*EPOCH or tick % RATE:
        raise ValueError("expected a strobe after initialization")
    n = tick // RATE
    k = (n & -n).bit_length()-1
    odd = n >> k
    if odd < 5:
        raise ValueError("strobe carries no queue age")
    val = (odd-5)//2+1
    length = val.bit_length()-1
    if length > EPOCH.bit_length()-1+k*(RAW_LENGTH-1):
        raise ValueError("tape exceeds reader capacity")
    return k, bin(val)[3:][::-1]


@dataclass(frozen=True)
class Wait:
    command: int
    tape: str

    @property
    def begin(self):
        return date(self.command, self.tape)

    @property
    def end(self):
        return date(self.command+1, advance(self.command, self.tape, 1))

    def insert(self, tape, phase):
        """First strictly interior candidate in one phase, checked by decoding."""
        if not 0 <= phase < 5 or len(binary(tape))+6 > len(self.tape):
            raise ValueError("phase or tape outside the guaranteed range")
        k = self.command+(phase-self.command) % 5
        tick = date(k, tape)
        while tick <= self.begin:
            k += 5
            tick <<= 5
        if tick >= self.end or decode(tick) != (k, tape):
            raise AssertionError("bad insertion")
        return tick


def window(minimum):
    """Reach a certified Y wait by evolving the fixed mismatched input."""
    if minimum < 0:
        raise ValueError("negative width")
    j, tape = 0, SEED
    for _ in range(5):
        j, tape = pass_once(j, tape)
    while True:
        for _ in range(3):
            j, tape = pass_once(j, tape)
        lead = tape.index("1")
        wait = Wait(j+lead, tape[lead:])
        if len(wait.tape) >= minimum:
            if (wait.command % 5 != 1 or (wait.command+len(wait.tape)) % 5 != 4
                    or wait.end <= 32*wait.begin):
                raise AssertionError("missing Y window")
            return wait


def terminal_run(n):
    """Check each decoded move of a complete competing path within one host wait."""
    if n < 0:
        raise ValueError("negative delay")
    tape = "0"*(5*n)+"00010000100001"
    host = window(len(tape))
    start = host.command+len(host.tape)-len(tape)
    if start % 5:
        raise AssertionError("restart outside phase zero")
    tick = date(start, tape)
    path = []
    for i in range(5*n+18):
        k, raw = decode(tick)
        if (k, raw) != (start+i, tape) or not host.begin < tick < host.end:
            raise AssertionError(("bad launch", i))
        path.append((tick, k, tape))
        if not raw:
            break
        high = raw[0] == "1"
        append = TABLE[k % 5] if high else ""
        cost = ((1 if high else 3) << k)+(2*body(append) << (k+len(raw)))
        tick += RATE*cost
        tape = advance(i, tape, 1)
    if path[-1][2] or len(path) != 5*n+18:
        raise AssertionError("missing terminal")
    return host, path


def canal(t):
    """One full spatial period, from the Canal's period-13 column recurrence."""
    a, b = 0x13D6, 0x1290
    row = []
    for _ in range(533):
        row.append(str((a >> (t % 13)) & 1))
        turn = (a >> 1) | ((a & 1) << 12)
        a, b = turn ^ (a | b), a
    if (a, b) != (0x13D6, 0x1290):
        raise AssertionError("failed to close Canal")
    return "".join(row)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=3)
    args = parser.parse_args()
    host, path = terminal_run(args.n)
    print("Host command", host.command)
    print("Host tape length", len(host.tape))
    print("Host appendant", TABLE[host.command % 5])
    print("Virtual commands before empty", len(path)-1)
    print("Virtual write phases", [k % 5 for _, k, tape in path if tape.startswith("1")])
    print("Virtual first and final ranks", path[0][1], path[-1][1])
    print("All launches strictly inside host wait",
          all(host.begin < tick < host.end for tick, _, _ in path))
