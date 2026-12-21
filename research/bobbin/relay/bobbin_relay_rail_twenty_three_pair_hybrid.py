"""Joint two-bit control and signed counter instructions on one Rule 30 orbit.

A command ABCD/abcd uses the old state in order 00, 01, 10, 11.
Capital positions give a counter action (0 decrements, 1 holds, 2
increments). Lowercase positions give the next state as a base-4 digit.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_switch as switch
from research.bobbin.relay import bobbin_relay_rail_twenty_three_pair as pair
from research.bobbin.relay import bobbin_relay_rail_twenty_three_pair_meter as meter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH, PULSES = 87726, 5109
FRONT, REAR = "0001222112", "211000000"
PARTS = (prime.X, switch.TILES["Z"], *finger.DIRECT, switch.TILES["0"], switch.TILES["1"])
PATHS = {
    "R": ("R1201", "05103010"),
    "T": ("L2000", "05101300"),
    "C": ("L0121", "00020411"),
    "M": ("R2121", "04200101"),
}
PHASE = tuple(switch._shift(w, z, tuple(map(int, prime.Q[:10]))) for w, z in prime.FIELDS)
DEMO = ("2002/3230", "1110/0213", "2201/0100")


def split(command):
    if len(command) != 9 or command[4] != "/" or set(command[:4]) - set("012"):
        raise ValueError("expected a command such as 2002/3230")
    return command[:4], pair.normalize(command[5:])


def tiles(gate):
    return FRONT + "".join(PARTS[int(c)] for c in PATHS[gate][1]) + REAR


@lru_cache(maxsize=4)
def panel(gate):
    return meter.record(PATHS[gate][0]) + "".join(PHASE[int(c)] for c in tiles(gate))


def record(command):
    actions, updates = split(command)
    # The leading arithmetic instruction rotates the two bits.
    # Undo that rotation in the table, independently of the actual state.
    corrected = "".join(updates[i] for i in (1, 3, 0, 2))
    bits = meter.record("L"+actions) + "".join(panel(g) for g in pair.WORDS[corrected])
    if len(bits) != WIDTH:
        raise RuntimeError("unexpected instruction width")
    return bits


def install(commands, state="00", *, repeat=("1111/0123",)):
    """Build independent physical slots. No evaluation of the live state."""
    if state not in ("00", "01", "10", "11") or not repeat:
        raise ValueError("expected two initial bits and a nonempty repeating tail")
    b, h = map(int, state)
    initial = meter.HEADER | (b << 18) | (h << 9)
    bits = f"{initial:0108b}"[::-1] + "".join(map(record, commands))
    return Row(bits[::-1], 1-len(bits), "".join(map(record, repeat)))


def read(row, count, *, backend="auto"):
    """Recover signed balances by first arrivals, using no command values."""
    if count < 0:
        raise ValueError("negative command count")
    probes = []
    for j in range(count+1):
        for delta in range(-j, j+1):
            k = PULSES*j+delta
            t, x = 77+12*k, -41+12*k-WIDTH*j
            probes += [((t-2, x-2, 1), j, delta), ((t, x-1, 2), j, delta)]
    probes.sort()
    engine, data = sample(row, [q for q, _, _ in probes], backend)
    low, result = {}, {}
    for (_, j, delta), raw in zip(probes, data, strict=True):
        if j in result:
            continue
        if len(raw) == 1:
            low[j, delta] = raw
        elif raw[1] == "1":
            result[j] = raw[0] + str(1-int(low[j, delta])), delta
        elif raw[0] != "0" or low[j, delta] != "0":
            raise RuntimeError("unexpected bits before the first report")
    if len(result) != count+1:
        raise RuntimeError("missing report")
    return engine, tuple(result[j] for j in range(count+1))


def strobes(row, count, *, backend="auto"):
    """A single raw bit per stage suffices whenever the balance is nonnegative."""
    if count < 0:
        raise ValueError("negative command count")
    windows = [(77+61308*j, -41-26418*j, 1) for j in range(count+1)]
    engine, data = sample(row, windows, backend)
    return engine, "".join(data)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="*")
    parser.add_argument("--state", default="00")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    commands = args.commands or DEMO
    row = install(commands, args.state)
    engine, states = read(row, len(commands), backend=args.backend)
    print(engine, "initial rays", len(row.data))
    for i, (bits, balance) in enumerate(states):
        print(i, bits, balance)


if __name__ == "__main__":
    main()
