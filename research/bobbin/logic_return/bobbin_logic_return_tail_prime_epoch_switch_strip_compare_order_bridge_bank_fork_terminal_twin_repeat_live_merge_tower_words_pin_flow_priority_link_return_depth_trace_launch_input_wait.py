"""Replay complete launch windows on literal western extensions."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input as choices
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def windows(bits, count, t, backend):
    """Depth 1 is first in bits and in each returned memory prefix."""
    if set(bits) - {"0", "1"} or count < 1 or t < 1:
        raise ValueError("expected a bit string, launch count and positive threshold")
    code = choices.launch.memory.program(0, 0)
    row = Row(bits[::-1] + code.data, -26-len(bits))
    probes = []
    for n in range(count):
        s = 8192*n
        probes.append((s, s-26-2*t, 2*t))
        probes.extend((s+i, s-26-i, 2) for i in range(t+1))
    name, values = sample(row, probes, backend)
    records = []
    for i in range(0, len(values), t+2):
        prefix = values[i][::-1]
        eyes = tuple(values[i+1:i+2+t])
        if (all(x == "11" for x in eyes)) != ("1" not in prefix):
            raise AssertionError(("silence", prefix, eyes))
        if "1" in prefix:
            depth = prefix.index("1")+1
            stop = next(j for j, v in enumerate(eyes) if v != "11")
            if depth != 2*stop-int(eyes[stop][1] == "0"):
                raise AssertionError(("address", prefix, eyes))
        records.append((prefix, eyes))
    return name, records


def check(t, modulus, phases, backend="auto"):
    """Truncate the seed at each given phase, with blank western exterior."""
    count = 2*modulus
    name, blank = windows("", count, t, backend)
    result = []
    for phase in phases:
        if not 0 <= phase < modulus:
            raise ValueError("phase out of range")
        bits = blank[phase][0]
        _, trace = windows(bits, count, t, backend)
        silent = [n for n, (_, eyes) in enumerate(trace) if set(eyes) == {"11"}]
        expected = [n for n in range(count) if (phase+n) % modulus == 0]
        if silent != expected:
            raise AssertionError(("phase", phase, silent, expected))
        for n, record in enumerate(trace):
            if record != blank[(n+phase) % modulus]:
                raise AssertionError(("rotation", phase, n, record))
        result.append((bits, silent))
    _, blocked = windows("1", count, t, backend)
    if any(set(eyes) == {"11"} for _, eyes in blocked):
        raise AssertionError("unexpected long wait with depth 1 occupied")
    return name, result


def intervene(k, d, backend="auto"):
    result = []
    count = 2**k
    for bit in "01":
        _, trace = windows("0"*(d-1)+"1"+bit, count+1, (d+1)//2, backend)
        for n in range(1, count):
            rank = (n & -n).bit_length()-1
            expected = (7, 8, 10, 12, 14)[rank]
            if trace[n][0].find("1")+1 != expected or expected >= d:
                raise AssertionError(("intervening", k, n, trace[n]))
        if "1" in trace[count][0][:d]:
            raise AssertionError(("clear", k, trace[count]))
        result.append(count-1)
    return result


if __name__ == "__main__":
    print("rotations", check(5, 8, range(8)), flush=True)
    for k, d in enumerate((7, 8, 10, 12, 14)):
        print("intervening", k, intervene(k, d), flush=True)
