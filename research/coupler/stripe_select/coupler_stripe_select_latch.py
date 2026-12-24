"""A stored record survives many address changes and repeated masked reads."""

from argparse import ArgumentParser
from research.coupler.stripe_select.coupler_stripe_select import word
from research.coupler.stripe_select.coupler_stripe_select_gate import advance, prior
from research.coupler.stripe_select.coupler_stripe_select_return import Put, build
from research.coupler.stripe_select.coupler_stripe_select_code import inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PATTERNS = dict(save=786, zero=55784, one=4015, toggle=224, set=288,
                clear=376, read=502, keep=58)


def act(op, b, p):
    """Logical reference used only to check sites after their physical evolution."""
    if op == "save":
        return 0, b
    if op in ("zero", "one"):
        return int(op == "one"), p
    if op == "read":
        return b | p, p
    if op in ("toggle", "set", "clear") and b:
        return b, {"toggle": 1-p, "set": 1, "clear": 0}[op]
    return b, p


def prepare(ops, sender=None, target=None):
    """Backsolve the passive tape before either incoming bit is supplied."""
    if not ops or any(op not in PATTERNS for op in ops):
        raise ValueError("nonempty list of latch instructions required")
    if target and ops[-1] != "read":
        raise ValueError("read before addressing the next receiver")
    z, i = 0, 1
    if target:
        z, i = build(z, i, target)
    for op in reversed(ops):
        v = PATTERNS[op]
        baseline = advance(v | (38 << 16), 8) % 1024
        z = prior(z, i, baseline, 10, 2) % (1 << i)
        z = inverse(prior(z, i, v, 16, 8), i+16, 56)
        i += 128
    if sender:
        z, i = build(z, i, sender)
    return word(z, i)


def requests(bits):
    if set(bits)-{"0", "1"}:
        raise ValueError("binary mask required")
    return [op for b in bits for op in (("one" if b == "1" else "zero"), "read")]


def replay(ops, b, p=0, sender=None, target=None, backend="auto", tail=""):
    if b not in (0, 1) or p not in (0, 1) or set(tail)-{"0", "1"}:
        raise ValueError("binary inputs required")
    tape = prepare(ops, sender, target)
    row = Row(tape+f"{b}1{p}{p}0"+tail)
    t, j = 0, len(tape)
    windows, expected = [], []

    def ordinary(start, pos, op, address):
        u, v = start+op.delay, pos-2*op.delay
        a, h = op.p ^ address, op.q ^ (1-address)
        c = (op.p if address else op.q) ^ op.fresh
        windows.append((u, u+v, 7))
        expected.append(f"{c}1{a}{a}0{h}{h}")
        return u, v, c, a

    if sender:
        t, j, b, p = ordinary(t, j, sender, b)
    for op in ops:
        j -= 128
        windows.extend(((t+56, j+16+t+56, 2), (t+56, j+22+t+56, 1)))
        expected.extend((f"{b}1", str(p)))
        b, p = act(op, b, p)
        t += 66
        windows.append((t, j+t, 2 if op == "read" else 1))
        expected.append(f"{b}1" if op == "read" else str(b))
    if target:
        t, j, b, p = ordinary(t, j, target, b)
    engine, frames = sample(row, windows, backend)
    for a, raw, result in zip(windows, frames, expected, strict=True):
        if raw != result:
            raise AssertionError((a, raw, result))
    if j != 1:
        raise AssertionError("tape boundary")
    return engine, t, tuple(frames)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mask", default="10110")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b in (0, 1):
        engine, t, v = replay(requests(args.mask), b, sender=Put(0, 0),
                              target=Put(0, 0), backend=args.backend)
        print(f"{engine}  input {b}  sender {v[0]}  mask {args.mask}  "
              f"answers {''.join(x[0] for x in v[6:-1:6])}  tick {t}  target {v[-1]}")


if __name__ == "__main__":
    main()
