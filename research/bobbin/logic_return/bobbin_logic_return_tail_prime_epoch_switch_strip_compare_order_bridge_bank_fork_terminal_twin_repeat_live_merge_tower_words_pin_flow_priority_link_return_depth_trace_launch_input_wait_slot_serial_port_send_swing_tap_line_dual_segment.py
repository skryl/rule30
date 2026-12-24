"""Literal four-bit records drive a chain of autonomous conditional writes."""
from itertools import product
from random import Random

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe as pipe
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap

PADDING = ((0, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 0),
           (0, 1, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1))


def expand(record):
    lock, x, y, a = record
    if record not in pipe.PACKETS:
        raise ValueError("four binary fields are required")
    return ((0, 0, 0, 0), (lock, x, y, a ^ (lock & (x == y)))) + PADDING


def update(e, record):
    lock, x, y, a = record
    return a ^ (e & (1-lock) & (x == y))


def prepare(u, e, program):
    raw = pipe.codes(tuple(q for r in program for q in expand(r)))
    initial = "00000"+str(u)+str(e)+"".join(map(str, raw[0]))
    return tap.board(0, 0, 1, 0, initial), raw


def replay(u, e, program, backend="auto"):
    row, stages = prepare(u, e, program)
    # Follow the control ray and sample the entire possibly nonblank western
    # extent. All sites farther west have an initial cone of zeros.
    width = len(stages[0])+1
    windows = [(2*k, row.start-2*k, width) for k in range(len(stages))]
    name, samples = tap.sample(row, windows, backend)
    answers = [e]
    for k, (raw, expected) in enumerate(zip(samples, stages)):
        near = tuple(map(int, raw[::-1]))
        if near[1:len(expected)+1] != expected:
            raise AssertionError(("unread tape", k))
        j, phase = divmod(k, 8)
        if phase == 0:
            if near[0] != answers[-1]:
                raise AssertionError(("incoming answer", j))
            if j == len(program):
                continue
            if near[1:9] != (0, 0, 0, 0)+program[j]:
                raise AssertionError(("literal record", j))
            answers.append(update(near[0], program[j]))
        elif phase == 2 and near[0] != answers[-1]:
            raise AssertionError(("four-tick answer", j))
    # Drop the control ray. Compare the whole region from tick four on.
    return name, answers, tuple(s[:-1] for s in samples[2:])


def verify(rest, backend="auto"):
    reference = None
    for record in pipe.PACKETS:
        for u, e in product((0, 1), repeat=2):
            name, answers, west = replay(u, e, (record,)+rest, backend)
            if reference is None:
                reference = west
            elif reference != west:
                raise AssertionError(("later raw data changed", record, u, e))
            if e == 0:
                low = answers
                continue
            passes = 1
            for j, (lock, x, y, _) in enumerate((record,)+rest):
                passes &= (1-lock) & (x == y)
                if low[j+1] ^ answers[j+1] != passes:
                    raise AssertionError(("dependence", j))
    return name


if __name__ == "__main__":
    if not tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    rng = Random(300816)
    allowed = [p for p in pipe.PACKETS if update(0, p) != update(1, p)]
    tail = tuple(rng.choice(allowed) for _ in range(63))
    print(verify(tail), "all 64 launches, 64 instructions with a passing suffix", flush=True)
    stop = tail[:39]+((0, 1, 0, 1),)+tail[40:]
    print(verify(stop), "all 64 launches, blocking at instruction 41", flush=True)
