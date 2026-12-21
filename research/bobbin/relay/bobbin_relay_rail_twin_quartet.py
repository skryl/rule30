"""A programmable four-state digit following any number of clock pulses.

The initial input pin chooses one of two entry markers. An independent
fixed-size field selects one of two permutations. All later words depend
only on the instruction list and their scheduled start times. Measurements
below are external diagnostics of one unchanged Rule 30 orbit.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd

from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.lamp_stop.quint_digit import traces
from research.general.rule30.rule30 import Row

# Raw word, width, and elapsed ticks at the command boundary.
WORDS = {
    "S": (0xC2A2E3C185261DF, 60, 45),
    "T": (0x31026B696234DFD31026B696234DFD31026BFA5961901EB87CA4F503117, 235, 176),
    "C": (int("f5767901eb87ca4f5767901eb87ca4f5767901eb87ca4f5767901eb87ca4f56d"
              "9e501eae1f2f76fb8760c2930efe15171e0c2930efe15171d830a8b8ec185497"
              "1a81bfa633bf1feb7105805261d830a8b8ec185261df", 16), 690, 511),
    "M": (0xD2C469BFA6204D6D2C469BFA6204D6D2C51A6DA3DD9E501EB87CA4F503117, 244, 182),
}
ENTER = (0x5C7830A4C3BF8545C760, 81, 48)
SELECT = ("SSSTTTT", "TSTTSTS")
RAISE = {"A": "STSTSCTT", "B": "STSTSTTC", "C": "STSCTTST", "D": "STSTSTCT"}
MARKERS = {
    "A": ("02020202002",),
    "B": ("020012122012121212",),
    "C": ("020202122121", "020202122202"),
    "D": ("020012202121221212",),
}


@lru_cache(maxsize=90)
def _block(record, tick):
    word, width, _ = record
    return f"{_prepare(PULSE[:tick], word, width):0{width}b}"


def _pack(program, tick):
    raw = []
    for op in program:
        record = WORDS[op]
        raw.append(_block(record, tick % 15))
        tick += record[2]
    return "".join(reversed(raw)), tick


def _check(program):
    if set(program)-WORDS.keys():
        raise ValueError("expected instructions over STCM")


def initial(program, data, flag, period="S"):
    """Prepare a finite prefix between a periodic program and blank space."""
    if data not in (0, 1) or flag not in (0, 1) or not period:
        raise ValueError("expected two bits and a nonempty repeating program")
    _check(program+period)
    frame = f"{KEEP << 3 | int(data) << 2:022b}"
    deck, tick = _pack(SELECT[int(flag)]+program, 4+ENTER[2])
    tape = deck+_block(ENTER, 4)+frame
    delta = sum(WORDS[c][2] for c in period)
    rounds = 15//gcd(15, delta)
    stock, _ = _pack(period*rounds, tick)
    return Row(tape, 1-len(tape), stock[::-1], "0")


def ports(program):
    """Locations of all command boundaries in (time, ray) coordinates."""
    _check(program)
    tick, ray = 891, 1223
    result = [(tick, ray)]
    for op in program:
        _, width, time = WORDS[op]
        tick += time
        ray += width
        result.append((tick, ray))
    return result


def decode(trace):
    """Read a complete quartet marker, or None for an incomplete trace."""
    for j, digit in enumerate(trace):
        i, d = divmod(j, 15)
        if digit == PULSE[-1-d]:
            continue
        if d == 10:
            for name, endings in MARKERS.items():
                if trace.startswith(endings, j):
                    return i, name
        break
    return None


def observe(row, program, *, backend="auto"):
    """Use a syntactic upper bound for the observation length."""
    engine, raw = traces(row, ports(program), 28+15*program.count("C"), backend=backend)
    return engine, [decode(t) for t in raw]


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", nargs="?", default="TTCMC")
    cli.add_argument("--data", type=int, choices=(0, 1), default=1)
    cli.add_argument("--flag", type=int, choices=(0, 1), default=0)
    cli.add_argument("--period", default="S")
    cli.add_argument("--rounds", type=int, default=0)
    args = cli.parse_args()
    if args.rounds < 0:
        cli.error("expected nonnegative rounds")
    row = initial(args.program, args.data, args.flag, args.period)
    program = args.program+args.period*args.rounds
    engine, samples = observe(row, program)
    print(engine, "operation  tick  ray  (pulses, label)")
    for op, (tick, ray), state in zip(" "+program, ports(program), samples, strict=True):
        print(f"{op:>12} {tick:6} {ray:6}  {state}")


if __name__ == "__main__":
    main()
