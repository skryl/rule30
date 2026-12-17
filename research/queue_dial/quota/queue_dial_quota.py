"""Backwards candidate tapes, four-state scan and the physical outlet.

The native replay starts at the last Duet frame, with a shortened western
interval. The full compiled clock and Duet run are covered by the Lean proof.
"""
from research.general.orbits.orbits import cone, first, sample
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Row, binary
from research.track.signal.track_signal import encode, table

TEN = "1"+"0"*9


def targets(program, quota):
    """Enumerate initial tapes. No actual input tape is passed here."""
    if quota < 0:
        raise ValueError("negative quota")
    rules = table(program)
    for j in range(quota+1):
        pool = [TEN]
        for i in reversed(range(j)):
            a = rules[i % 8]
            older = []
            for v in pool:
                older.append("0"+v)
                if v.endswith(a):
                    older.append("1"+v[:len(v)-len(a)])
            pool = older
        yield from pool


def scan(tape, candidates):
    """Return the register state (0..3) and padded instruction count."""
    tape = binary(tape)
    state, count = 3, 0
    for candidate in candidates:
        for a, b in zip(tape, candidate):
            state &= 3 if a == b else 1
            count += 1
        if len(tape) == len(candidate) and state & 2:
            state = 2
        else:
            state |= 2
        count += 1
    return state, count+19-count % 11


def replay(flag, tail="", backend="auto"):
    """Replay transfer, pulse or shield and the first fixed-site report."""
    ref, _, pin, due = compile_row("", "")
    start = -due-50
    target = cone(ref, start+1, pin)
    code = "00110" if flag else "00001"
    row = Row(backward(target, (0,))+code+binary(tail), start)
    mode, (front, shield, pulse) = sample(
        row, [(1, start+1, len(target)+1), (6, pin-9, 9), (29, pin-19, 10)], backend)
    if front != target+str(int(flag)):
        raise AssertionError("incorrect transfer")
    if flag and int(pulse[::-1], 2) != 320:
        raise AssertionError("missing pulse")
    if not flag and int(shield[::-1], 2) not in (176, 432):
        raise AssertionError("missing shield")
    _, event = first(row, "00", due+33, backend, site=2, vertical=True)
    if event != (due+1 if flag else None):
        raise AssertionError(("first pair", event, flag))
    return mode, event


if __name__ == "__main__":
    for bit in "01":
        result, width = scan(encode(bit), targets("0", 10))
        print(bit, result, width, *replay(not (result & 1)))
