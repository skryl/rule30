"""A fixed cycle of Rule 30 pin commands regenerates and checks 0110."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.tag_relay_apex.pin import tag_relay_apex_pin as pin


def _body(active, armed, good):
    if active:
        return 5 if good else 1
    if armed:
        return 2
    return 4 if good else 0


def step(slot, m, bit):
    """Consume the actual bit, including a possible physical erasure."""
    if slot == 0:
        return _body(m == 2, (m & 1) and bit, not bit)
    if slot == 1:
        return _body(m & 1, m == 2, (m & 4) and bit)
    if slot == 2:
        return (2 if m & 1 or m == 2 else 0) + (4 if m & 4 and bit else 0)
    if slot == 3:
        return (m & 2) + (1 if m & 4 and not bit else 0)
    return m & 2


# The same five tables repeat on every input and in every loss experiment.
COMMANDS = tuple(tuple(tuple(pin.ENCODE[step(slot, m, bit)] for bit in range(2))
                       for m in range(8)) for slot in range(5))


@dataclass(frozen=True)
class Attempt:
    sent: str
    received: str
    decision: int


def tick(i):
    return pin.PERIOD*i+pin.AT


def packets(readings, changes):
    """The receiver decision is measured on the fifth visit."""
    for k in range(0, len(readings), 5):
        sent = "".join(str(readings[j]) for j in range(k, k+4))
        received = "".join(str(readings[j] ^ (j in changes)) for j in range(k, k+4))
        decision = readings[k+4]
        if decision != (received == "0110"):
            raise AssertionError((sent, received, decision))
        yield Attempt(sent, received, decision)


def replay(mark, frames, losses=(), *, backend="auto", future="11001"):
    """Run a single light cone. Each loss clears the first high of one copy.

    Mark 0 sends ordinary zeros. Mark 1 sends one ordinary 1000 frame
    and arms the retry routine. Mark 2 starts at an already active frame.
    Losses count from zero among active frames, excluding the ordinary one.
    """
    losses = tuple(losses)
    if mark not in range(3) or frames < 1:
        raise ValueError("expected a start in 0..2 and a positive frame count")
    count = frames - 1 if mark == 1 else frames if mark == 2 else 0
    if any(k not in range(count) for k in losses):
        raise ValueError("loss must identify a genuine active frame")
    changes = {5*(k+(mark == 1))+1 for k in losses}
    out = pin.replay(mark, COMMANDS*frames, future, flips=changes, backend=backend)
    if any(not out.samples[i] for i in changes):
        raise AssertionError("edit did not erase an actual high")
    return out, tuple(packets(out.samples, changes))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("mark", type=int, choices=range(3))
    cli.add_argument("frames", type=int)
    cli.add_argument("--lose", type=int, action="append", default=[])
    args = cli.parse_args()
    run, trace = replay(args.mark, args.frames, args.lose)
    print(run.backend, run.duration, "ticks")
    for n, packet in enumerate(trace):
        print(tick(5*n), packet)
