"""A Rule 30 growth controller whose final bit selects a stationary alarm."""

import argparse

from research.double.live_scale import double_live_scale as sc
from research.double.live.double_live import seed
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import STRIDE, WORD, levels


def ruler(mode, m):
    """Two periodic stripes per pass. The operand is not available here."""
    s = sc.stretch(1, m)
    cap = s*m
    out = []
    for k in range(levels(cap)):
        invert = (k == 0) ^ (mode and k % 2 == 1)
        for j in range(cap+1):
            x = j//s
            r = x >> k
            phase = (invert if r % 2 else True) ^ (r >> 1 & 1)
            out.append("1" if phase else "0")
            out.append("0" if x % (2 << k) == 1 << k else "1")
    return "".join(out)


def install(mode, m, n, word=0):
    return seed(ruler(mode, m), sc.operand(1, m, n), word)


def table(mode):
    return (sc.Line(1, False), sc.Line(0, mode))


def advance(mode, state):
    """One ordinary source instruction including the parity-controlled exit."""
    pc, x, y = state
    if pc.label == "test" and pc.half and not (y if pc.side else x):
        return sc.State(sc.PC("stop" if pc.phase else "reject"), x, y)
    return state.step(1, table(mode))


def observe(mode, m, row, ticks, backend="auto", *, flip=None):
    """Read every physical debit and each transfer bit, with no access to n.

    A flip, when requested, toggles site 1 after sampling the terminal
    bit at tick flip. The exit instruction uses the resulting physical bit.
    """
    if ticks < 0:
        raise ValueError("negative observation time")
    cap = sc.stretch(1, m)*m
    period = STRIDE*(cap+1)
    pc = sc.start(table(mode), 1)
    _, raw = sample(row, ((t, -123, 126) for t in range(ticks+1)), backend,
                    flip=None if flip is None else (flip, 1))
    due = k = growth = 0
    pending = None
    visits = []
    for t, cells in enumerate(raw):
        if flip == t and (t != pending or not pc.half):
            raise ValueError("a flip must target the final controller bit")
        if (cells[-len(WORD):] == WORD) != (due == t and pc.label == "stop"):
            raise AssertionError(("unexpected literal alarm", t))
        if t == pending:
            controller = cells[124] == "1"
            if controller != pc.phase:
                raise AssertionError(("controller", t, pc, controller))
            pending = None
            if pc.half:
                pc = sc.PC("stop" if controller ^ (flip == t) else "reject")
                due = t+1
            else:
                k += 1
                growth += int(pc.fast)
                pc = sc.PC("test", 1-pc.side, mode and controller, int(controller))
                due = k*period
            continue
        if t != due:
            continue
        pulse = None
        if pc.label == "test":
            pulse = (cells[0] == "1") ^ (cells[66] == "1" or cells[2] == "0")
        visits.append((t, pc, pulse))
        stride = STRIDE*3**(levels(m)-growth)*(1 << k)
        if pc.label in ("reject", "stop"):
            due = None
        elif pc.label == "inc":
            rate = 3 if pc.fast else 1
            if pc.paid+1 < rate:
                pc = pc._replace(paid=pc.paid+1)
                due = t+1
            else:
                pc = sc.PC("test", pc.side, pc.fast, 1-pc.phase, False)
                due = t+stride-rate
        elif pulse:
            if pc.half:
                pc = sc.PC("inc", pc.side, pc.fast, pc.phase)
                due = t+1
            else:
                pc = pc._replace(half=True)
                due = t+stride
        elif pc.fresh and not pc.half:
            pc, due = sc.PC("reject"), t+1
        else:
            pending, due = t+58, None
    if flip is not None and flip > ticks:
        raise ValueError("the intervention lies outside the sample")
    return visits


def replay(mode, m, n, *, word=0, ticks=None, backend="auto"):
    """Compare all observations with the unedited two-counter orbit."""
    if ticks is None:
        ticks = STRIDE*(sc.stretch(1, m)*m+1)*levels(m)
    if ticks < 0:
        raise ValueError("negative observation time")
    row = sc._prefix_from_streams(ruler(mode, m), sc.operand(1, m, n), word, ticks)
    state = sc.State(sc.start(table(mode), 1), n, 0)
    visits = []
    for t, pc, pulse in observe(mode, m, row, ticks, backend):
        if pc != state.pc:
            raise AssertionError(("control", t, state, pc))
        if pulse is not None and pulse != ((state.y if pc.side else state.x) > 0):
            raise AssertionError(("operand", t, state, pulse))
        visits.append((t, state))
        state = advance(mode, state)
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--grow", action="store_true")
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    for tick, state in replay(args.grow, args.n if args.capacity is None else args.capacity,
                              args.n, ticks=args.ticks):
        print(tick, state)
