"""Compare causal strips from a sampled phase and an independent western tail."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait as waits
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def strips(bits, count, d, t, backend):
    if set(bits) - {"0", "1"} or count < 1 or d < 0 or t < 0:
        raise ValueError("invalid strip coordinates or western data")
    code = waits.choices.launch.memory.program(0, 0)
    row = Row(bits[::-1]+code.data, -26-len(bits))
    probes = [(8192*n+i, 8192*n-26-i-d, d+39+2*i)
              for n in range(count) for i in range(t+1)]
    name, values = sample(row, probes, backend)
    return name, [values[i:i+t+1] for i in range(0, len(values), t+1)]


def phase(s, count, d, t, tail, backend="auto"):
    if s < 0 or d+2*t < 1:
        raise ValueError("positive window width and nonnegative phase required")
    width = d+2*t
    code = waits.choices.launch.memory.program(0, 0)
    _, cells = sample(code, [(8192*s, 8192*s-26-width, width)], backend)
    bits = cells[0][::-1]+tail
    name, reference = strips("", s+count, d, t, backend)
    _, probe = strips(bits, count, d, t, backend)
    for n in range(count):
        if probe[n] != reference[s+n]:
            raise AssertionError(("strip", n, s, bits))
    return name, bits, count*(t+1)


def blocked(bits, t, cycles=2, backend="auto"):
    """Check one short-period example through the full general read bound."""
    period = 2**(2*t+1)
    count = cycles*period
    code = waits.choices.launch.memory.program(0, 0)
    row = Row(bits[::-1]+code.data, -26-len(bits))
    probes = []
    for n in range(count):
        s = 8192*n
        probes.append((s, s-26-2*t-1, 2*t+1))
        probes.extend((s+i, s-26-i, 3) for i in range(t+2))
    name, values = sample(row, probes, backend)
    answers = []
    for i in range(0, len(values), t+3):
        memory = values[i][::-1]
        if "1" not in memory[:-1]:
            raise ValueError("the given threshold is reached")
        d = memory.index("1")+1
        u = int(memory[d])
        j = (d+1)//2
        # At time j+1 the comparison lies one cell east of sensor d.
        comparison = int(values[i+j+2][1+d%2])
        if comparison != int((u ^ (j%2)) == d%2):
            raise AssertionError(("comparison", bits, i, d, comparison))
        answers.append((d, comparison))
    if any(answers[i] != answers[i%period] for i in range(count)):
        raise AssertionError(("period", bits, t, answers))
    return name, period, sorted(set(answers))


if __name__ == "__main__":
    for s in (0, 1, 3, 6):
        print("phase", s, phase(s, 10, 4, 6, "101011001"), flush=True)
    for bits in ("100", "011", "111"):
        print("blocked", bits, blocked(bits, 1), flush=True)
