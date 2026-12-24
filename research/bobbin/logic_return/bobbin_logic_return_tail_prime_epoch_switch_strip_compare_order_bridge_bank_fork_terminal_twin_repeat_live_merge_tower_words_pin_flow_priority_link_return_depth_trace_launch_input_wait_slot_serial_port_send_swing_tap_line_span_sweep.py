"""A generated level alternates the inlet of whole-word sweeps."""

from random import Random

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe as pipe
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span as span

D = 8
PERIOD = span.BASE << 3


def load(enable, program):
    return span.tap.board(0, 0, 1, 0, "0"*(D-2)+str(enable)+
                          "".join(map(str, pipe.codes(program)[0])))


def decode(raw):
    if len(raw) % 4:
        raise ValueError("incomplete packet")
    result = []
    while raw:
        result.append(raw[:4])
        raw = tuple(raw[i+4] ^ pipe.mask(*raw[i:i+4]) for i in range(len(raw)-4))
    return tuple(result)


def sweep(control, program):
    result = []
    for packet in program:
        new = pipe.write(control, packet)
        if pipe.recover(control, new) != packet:
            raise AssertionError("lost packet")
        result.append(new)
        control = new
    return tuple(result)


def controls(enable, steps):
    """Use only the clock with a blank downstream interval."""
    clock = int(load(0, ()).data[::-1], 2)
    for _ in range(steps):
        yield tuple(map(int, f"{(clock & 15) ^ enable:04b}"))
        for _ in range(2):
            clock ^= (clock >> 1) | (clock >> 2)


def window(t, size):
    return t, t-48-D-4*size, 4+4*size


def check(rows, enable, program=None):
    readings = list(map(span.read, rows))
    if program is None:
        program = decode(readings[0][4:])
    for i, (raw, control) in enumerate(zip(readings, controls(enable, len(rows)))):
        if raw[:4] != control or decode(raw[4:]) != program:
            raise AssertionError(("inlet or packet mismatch", i, enable, raw))
        program = sweep(control, program)
    return program


def replay(enable, program, visits=0, steps=16, backend="auto"):
    if enable not in (0, 1) or not program or steps < 2 or visits < 0:
        raise ValueError("bad sweep layout")
    prepared = load(enable, program)
    windows = set()
    for n in range(visits+1):
        t = n*PERIOD
        if n:
            windows.update(span.tap.probes(t-PERIOD//2))
            windows.update(span.tap.probes(t))
        windows.update(window(t+2*i, len(program)) for i in range(steps))
    windows = sorted(windows)
    name, data = span.tap.sample(prepared, windows, backend)
    samples = dict(zip(windows, data))
    answers = []
    for n in range(visits+1):
        t = n*PERIOD
        e = enable ^ (n % 2)
        rows = [samples[window(t+2*i, len(program))] for i in range(steps)]
        check(rows, e, None if n else program)
        if n:
            def read(s):
                return span.tap.scan([samples[w] for w in span.tap.probes(s)])[1]
            d, u, x, value = read(t-PERIOD//2)
            address = read(t)[0]
            if d != 6 or value != (u ^ x) or value != e:
                raise AssertionError(("wrong XOR control", n, d, value))
            if address < D or (address == D) != bool(value):
                raise AssertionError(("wrong route", n, address, value))
            answers.append((e, address))
    return name, answers


if __name__ == "__main__":
    if not span.tap.EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    random = Random(39007)
    packets = tuple(random.choice(pipe.PACKETS) for _ in range(64))
    for mode in (0, 1):
        print("64 packets, 24 sweeps at each of 5 visits", mode,
              replay(mode, packets, visits=4, steps=24), flush=True)
