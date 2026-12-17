"""Replay ten-tick copy, clear and rewrite cycles of the moving Echo bit.

An optional diagnostic complements one site after its sampling tick.
Both ordinary launches start from the original Echo rows.
"""
from argparse import ArgumentParser

from research.compass.overview import compass
from research.motor.echo import motor_echo as echo
from research.motor.landing import motor_landing as landing
from research.general.orbits import orbits
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row


# Offsets -2 to +1 in one cycle, b is the datum and n its complement.
CYCLE = ("00b1", "?b1n", "?0nb", "?b1?", "?0n0", "?bn?", "?01b", "??1?", "??1b")
TAP = (0, -1, 0, 2, -1, 2, 1, 1, 3, 2)


def line(b):
    """The infinite version has a 101-cell periodic west background."""
    if b not in (0, 1):
        raise ValueError("binary input required")
    return Row(echo.source(1+int(b)), 0, "".join(map(str, compass.BARE)))


def _checks(d, n, b, edit):
    if n < 0 or b not in (0, 1):
        raise ValueError("nonnegative cycle number and binary input required")
    if edit is not None and (b != 1 or not 0 <= edit <= 10*n):
        raise ValueError("edits require a tick through the last read on input 1")
    checks = {}
    flip = None
    if edit is not None:
        i, t = divmod(edit, 10)
        flip = edit, d+i+TAP[t]
        checks[edit, flip[1], 1] = str(compass.stock(200+TAP[t]-t, t))
    for k in range(n+1):
        bit = int(b) if edit is None or edit >= 10*k else 0
        if bit:
            checks[10*k, d+k-20, 33] = "".join(str(compass.stock(i)) for i in range(180, 213))
        for t, pattern in enumerate(CYCLE):
            if edit is not None and 10*k <= edit < 10*k+t:
                break
            checks[10*k+t, d+k-2, 4] = pattern.replace("b", str(bit)).replace("n", str(1-bit))
    return checks, flip


def _compare(samples, checks):
    for key, pattern in checks.items():
        got = samples[key]
        assert all(a in ("?", c) for a, c in zip(pattern, got)), (key, pattern, got)


def plain(n, b, *, edit=None, backend="auto"):
    """Check every visit on the plain background through the nth one."""
    checks, flip = _checks(200, n, b, edit)
    windows = sorted(checks)
    runner, cells = orbits.sample(line(b), windows, backend, flip=flip)
    _compare(dict(zip(windows, cells)), checks)
    return runner


def replay(q, b, *, edit=None, full=False, backend="auto"):
    """Include the late comparison, steering write and stationary output."""
    plan = echo.grow(q)
    d, n = plan.start+200, plan.write_time//10
    assert plan.address == d+n
    checks, flip = _checks(d, n, b, edit)
    accepted = int(edit is not None or not b)
    u, j = plan.ticks, plan.ray+plan.ticks
    checks[u-1, j-1, 3] = f"10{1-accepted}"
    checks[u, j-36, 38] = echo.bits(landing.mark(accepted), 38)
    checks[u+11, j-9, 1] = str(accepted)
    through = u+220+65*((j-18)//19) if full else u+11
    windows = sorted([*checks, *((t, 0, 1) for t in range(through+1))])
    runner, cells = orbits.sample(echo.launch(plan, 1+int(b)), windows, backend, flip=flip)
    seen = dict(zip(windows, cells))
    _compare(seen, checks)
    signal = first("".join(seen[t, 0, 1] for t in range(through+1)))
    assert signal is None or signal >= u+11
    if full:
        assert (signal is not None) == bool(accepted)
    return landing.Result(runner, u, j, int(seen[u+11, j-9, 1]), signal, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="?", default=0)
    parser.add_argument("--edit", type=int, help="diagnostic flip tick on input 1 only")
    parser.add_argument("--full", action="store_true", help="follow the return to site 0")
    args = parser.parse_args()
    plan = echo.grow(args.q)
    print("Input", plan.start+200, "last read", plan.address, "cycles", plan.write_time//10)
    for bit in (0, 1) if args.edit is None else (1,):
        print(bit, replay(args.q, bit, edit=args.edit, full=args.full))
