"""Exercise a repeated priority command on both inputs of one physical target."""

from argparse import ArgumentParser
from itertools import combinations, product

from research.coupler.stripe_quartet.coupler_stripe_quartet_carry import signature, split
from research.coupler.stripe_quartet.coupler_stripe_quartet_signal import pulse
from research.coupler.stripe_switch.coupler_stripe_switch import boundary
from research.coupler.stripe_switch.coupler_stripe_switch_table import profile
from research.coupler.stripe_switch.coupler_stripe_switch_tower import histories
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PINS = (188, 189, 232, 233, 279, 280)
NAMES = ("hold", "set", "invert", "clear")
PORTS = (197, 388, 328, 319)
UPPER = (50113, 19327, 37676, 23530)
CONTROLS = (82, 61, 49, 7)


def seed(bits):
    if len(bits) != 6 or set(bits)-{0, 1}:
        raise ValueError("expected six input bits")
    # At this phase all three guarded positions and their western neighbors start low.
    base = [str(word >> 2 & 1) for q in (8, 3, 80, 82) for word in profile(q)[1:]]
    for i, b in zip(PINS, bits):
        if base[i-140] != "0":
            raise AssertionError("busy input")
        base[i-140] = str(b)
    return Row("".join(base), 140, left=boundary(139, -1))


def evaluate(pair, q):
    return pair[0] ^ (pair[1] | q)


def inspect(bits, backend="auto"):
    row = seed(bits)
    times = [1, 24, 30, 45, 117, 131]+list(range(294, 337))
    name, frames = sample(row, [(t, 140-t, 249) for t in times], backend)
    table = {t: tuple(map(int, word)) for t, word in zip(times, frames)}
    a, b, c = (bits[i] | bits[i+1] for i in (0, 2, 4))
    state = 0 if a else 1 if b else 2 if c else 3
    code = divmod(state, 2)
    if (table[1][49], table[1][93], table[1][140]) != (a, b, c):
        raise AssertionError("wrong input gates")
    if (table[24][93], table[30][140], table[45][140]) != (
            (1-a)*b, (1-b)*(1-c), b | c):
        raise AssertionError("wrong intermediate writes")
    if table[117][:141] != table[131][:141] or table[117][139:141] != (a | b, a | ((1-b)*c)):
        raise AssertionError("wrong message")
    for t in range(294, 323):
        if table[t] != table[t+14]:
            raise AssertionError("missing full return")
        first = next(j for j, (x, y) in enumerate(zip(table[t], table[t+7]), 140) if x != y)
        if first != PORTS[state]:
            raise AssertionError(("wrong seven-tick break", state, t, first))
    for n in range(3):
        operands = []
        actions = []
        for t in (296+14*n, 300+14*n):
            now, after = table[t], table[t+1]
            if now[141:143] != code or now[144] != 0:
                raise AssertionError("wrong command or second target")
            old = now[143]
            if after[143] != evaluate(code, old):
                raise AssertionError("wrong apply")
            operands.append(old)
            next_code = after[143:145]
            actions.append(next_code)
            if table[t+2][145] != evaluate(next_code, after[145]) or table[t+2][145] != 1-(a | b):
                raise AssertionError("wrong next action")
        previous = table[299+14*n]
        if any(previous[j] == code[j-139] or not (previous[j+1] | previous[j+2])
               for j in (139, 140)):
            raise AssertionError("wrong transmission")
        if set(operands) != {0, 1} or actions != [((1-a)*b, 1-(a | b)), (a | b | c, a | b)]:
            raise AssertionError("missed a truth table row or next operation")
    return name, state, tuple(operands), tuple(actions)


def decode(data, changes=False):
    """Classify the first control without a phase, address, pin or elapsed time."""
    if len(data) != 28:
        raise ValueError("expected a rank-one target period")
    east, west = pulse(data, changes), 0
    mask = (1 << len(data))-1

    def rotate(word, shift):
        return (word >> shift) | ((word << (len(data)-shift)) & mask)

    for i in range(max(UPPER)+1):
        if east == rotate(east, 7) and west == rotate(west, 7):
            for state, bits in enumerate(CONTROLS):
                pattern = bits * (1+(1 << 7)+(1 << 14)+(1 << 21))
                if not east and any(west == rotate(pattern, d) for d in range(7)):
                    return state, i-1
            break
        east, west = west, rotate(east, 1) ^ (east | west)
    raise ValueError("unrecognized upper trace")


def upper(backend="auto", date=100000):
    traces, reports = [], []
    for i, tap in enumerate(UPPER):
        bits = tuple(int(k == 2*i+1) for k in range(6))
        engine, sites, (trace,) = histories(seed(bits), [tap], date, backend)
        if sites != (PORTS[i], tap):
            raise AssertionError(("bad upper address", sites, i))
        raw, changes = signature(trace, 28)
        for data, flag in ((raw, False), (changes, True)):
            if decode(data, flag) != (i, tap-PORTS[i]):
                raise AssertionError("missed command")
        traces.append(trace)
        reports.append((engine, NAMES[i], tap+8, raw))
    for x, y in combinations(traces, 2):
        for d in range(28):
            split(x[:58], y[d:d+58], 28)
    return reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--upper", action="store_true")
    args = parser.parse_args()
    if args.upper:
        for engine, name, target, raw in upper(args.backend):
            print(f"{engine}  target {target}  {raw}  decoded {name}")
        return
    seen = set()
    for bits in product((0, 1), repeat=6):
        engine, state, (q, r), actions = inspect(bits, args.backend)
        if state not in seen:
            seen.add(state)
            later = [NAMES[2*a+b] for a, b in actions]
            print(f"{engine}  {NAMES[state]}  first difference {PORTS[state]}  "
                  f"old {q}, {r}  following {later[0]}, {later[1]}")


if __name__ == "__main__":
    main()
