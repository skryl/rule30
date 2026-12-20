"""Repeated nondestructive zero probes and an autonomous clamp to one unit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import field
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet_loop import TERMINATOR
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


O3 = "202121212"
PAYLOAD = "10011010111100011000011101000100"


def program(keep, b, payload=PAYLOAD):
    """The program, including any payload, is independent of the initial count."""
    if keep < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative number of probes and one control bit")
    if not binary(payload):
        raise ValueError("empty payload")
    body = field(TERMINATOR)
    result = str(int(b)) + body[1:] + unscan(Q*16, payload)
    result = field(echo.ROUTE) + unscan(Q*18, result)
    for _ in range(keep):
        result = echo.STOCK + unscan(Q*34, result)
    return result


def install(h, keep, b, payload=PAYLOAD, backend="auto"):
    source = echo.install(h, backend)
    raw = program(keep, b, payload)
    return Row(raw[::-1]+source.data, source.start-len(raw), source.left, source.right)


class Trial(NamedTuple):
    engine: str
    probes: str
    pin: int
    report: int
    count: int
    marker: str
    payload: str


def replay(h, keep, b, *, payload=PAYLOAD, flip=None, backend="auto"):
    """Flip an optional single generated cell for a separate causal trial."""
    if flip is not None and (h == 0 or flip not in ("command", "report") or (flip == "report" and b)):
        raise ValueError("pin trials require h>0, report trials also require the keep command")
    x = install(h, keep, b, payload, backend)
    t, r = 408*keep, 36+632*keep
    pin = t+216, t+216-r-278
    gate = t+220, t+220-r-276
    edit = {None: None, "command": pin, "report": gate}[flip]
    windows = [(220+408*k, -92-224*k, 1) for k in range(keep)]
    windows.extend([(*pin, 1), (*gate, 1)])
    s, w = t+408, r+632
    windows.append((s, s-w-len(payload)+1, len(payload)))
    windows.extend((u, u-w+1, 2) for u in range(s, s+96*h+26))
    engine, words = sample(x, windows, backend, flip=edit)
    observed = meet._trits(words[keep+3:])
    count = 0
    while observed.startswith(Q*4, count*48):
        count += 1
    suffix = observed[count*48:]
    marker = next((name for raw, name in ((meet.FENCE, "F"), (O3, "O3"))
                   if suffix.startswith(raw)), None)
    if marker is None:
        raise RuntimeError("expected a complete output train and either F or O3")
    return Trial(engine, "".join(words[:keep]), int(words[keep]), int(words[keep+1]),
                 count, marker, words[keep+2][::-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial count is twice h")
    parser.add_argument("control", type=int, choices=(0, 1), help="0 keeps the count, 1 clamps it")
    parser.add_argument("--keep", type=int, default=0, help="additional earlier probes")
    parser.add_argument("--flip", choices=("command", "report"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    trial = replay(args.h, args.keep, args.control, flip=args.flip, backend=args.backend)
    print("runner", trial.engine)
    print("earlier reports", trial.probes)
    print("command XOR zero", trial.pin)
    print("report", trial.report)
    print("remaining count", trial.count, "mode", trial.marker)
    print("restored payload", trial.payload)


if __name__ == "__main__":
    main()
