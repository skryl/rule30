"""Literal tag-command replay of the Spur latch on small stride examples.

The replay also checks the external sample clock by the exact Queue rank
identity. It does not simulate a Rule 30 cone or compile a two-counter table.
"""
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track


def tick(meter, phase, head, target):
    """0..3 follow a Y, 5..8 follow an X, 4 is the permanent alarm."""
    if meter == 4 or not head:
        return meter
    r = meter if meter < 4 else meter - 5
    if phase % 4 >= 2:
        return r
    if meter > 4:
        return meter
    if phase < 4:
        return 5 + (r + 1) % 4
    return 4 if r == target else 5


def body(text):
    return int("".join("6" if b == "1" else "4" for b in text[::-1]) or "0", 8)


def example(h, extra, payload="1011", leading="1"):
    """One power-of-two selection pass, including its full Y generation."""
    if h < 0 or extra not in (0, 2, 3) or leading not in ("0", "1") or not payload:
        raise ValueError("invalid stride, leading bit or payload")
    k = h + extra
    size = 5 << k
    word = leading + "1" * (size - 1)
    tape, meter = encode(word), 0
    program = track(payload).program
    start = body(tape) + 1
    extent, elapsed, earlier = 3 * len(tape), 0, 0
    command, first = 0, None
    for _ in range(2 * (k + 2)):
        for _ in range(len(tape)):
            phase = command % 8
            scale = 1 << (3 * command)
            sample = elapsed + 3 * scale
            if sample <= earlier or start + elapsed != scale * (body(tape) + 1):
                raise AssertionError("incorrect clock")
            earlier = sample
            bit = tape[0] == "1"
            meter = tick(meter, phase, bit, (h + 1) % 4)
            if meter == 4 and first is None:
                first = command
            added = program.rules[phase] if bit else ""
            elapsed += (1 if bit else 3) * scale + (body(added) << extent)
            extent += 3 * len(added)
            tape = tape[1:] + added
            command += 1
    if tape != encode(payload):
        raise AssertionError("incorrect output word")
    return command, meter, first


if __name__ == "__main__":
    for d in (0, 2, 3):
        duration, register, event = example(1, d)
        print(f"excess {d}, commands {duration}, final register {register}, "
              f"first triggering command {event}")
