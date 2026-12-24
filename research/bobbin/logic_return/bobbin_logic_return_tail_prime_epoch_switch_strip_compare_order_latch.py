"""Use two independent comparisons to control a recurring literal write."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order as order
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_wake as wake
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def setup(s):
    if s not in (0, 1):
        raise ValueError("expected a target bit")
    word = (0x22116, 0x3192)[s]
    return "".join(str(2*((word >> j) & 1)) for j in range(21))


def tests(a, b, c, d):
    return order.compare(a, b), order.write(c, d, 0)


def layout(cells, q, s, backend="auto"):
    if q not in (0, 1):
        raise ValueError("expected a register bit")
    code = [c.digits() for c in order.complete(cells)]
    width = 14*((14+15*(sum(map(len, code))+61)+13)//14)
    terminal = order.LEAD + order.WALL*(1+width//14)
    # No shift during the 21-tick preparation. previous() normally
    # consumes two sites per comparison, so supply those sites here.
    tape = order.previous(setup(s), "00"+terminal, backend)[:len(terminal)]
    for digits in reversed(code):
        tape = order.previous(digits, tape, backend)
    if tape[width:] != order.WALL*2:
        raise AssertionError("incorrect fixed exterior")
    return Row(tape[:width][::-1]+str(int(q))+"1", 1-width, left=order.WALL)


def record(cells, q, s, cycles, width, backend="auto"):
    if cycles < 1 or width < 18:
        raise ValueError("expected a positive cycle count and at least eighteen rays")
    cells = tuple(cells)
    row = layout(cells, q, s, backend)
    t = r = 0
    checks = []
    for c in order.complete(cells):
        checks.append(((t, r+1-t, 2), f"{int(q)}1"))
        for digit in c.digits():
            checks.append(((t, r-1-t, 2), f"{int(digit):02b}"))
            t += 1
        q = c.reference(q)
        r += 2
    checks.append(((t, r+1-t, 2), f"{int(q)}1"))
    for digit in setup(s):
        checks.append(((t, r-1-t, 2), f"{int(digit):02b}"))
        t += 1
    checks.append(((t, r+1-t, 2), f"{int(q)}1"))
    t += 40
    r += 16
    windows = [(t+j, r+2*(j//5)-t-j-wake.WEST, wake.WEST+1+width)
               for j in range(5*cycles+1)]
    engine, data = sample(row, [w for w, _ in checks]+windows, backend)
    for (window, expected), actual in zip(checks, data[:len(checks)], strict=True):
        if actual != expected:
            raise AssertionError((window, expected, actual))
    trace = data[len(checks):]
    values = []
    for n in range(cycles+1):
        entry = trace[5*n][wake.WEST+1:wake.WEST+18]
        prefix = ("011011110101001", "110001001011100")[q]
        if entry != prefix+str(int(s))+"1":
            raise AssertionError(("load", n, q, s, entry))
        values.append((int(entry[0]), int(entry[15])))
        if n < cycles:
            gate = trace[5*n+1][wake.WEST+16:wake.WEST+19]
            out = trace[5*n+2][wake.WEST+18]
            if gate != f"{(1-q) | s}{int(q)}{1-s}" or out != str(s ^ q):
                raise AssertionError(("gate", n, q, s, gate, out))
            q, s = 1-q, s ^ q
    return engine, t, r, tuple(values), trace


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in ((3, 1), (1, 3)):
        for target in (0, 1):
            program = tests(a, b, 2, 1)
            name, start, ray, values, trace = record(program, 0, target, 240, 512, args.backend)
            visits = wake.repeated(trace, (4, 8, 16))
            print(f"{name} A={a} B={b} target={target} start={start} ray={ray} "
                  f"first five={values[:5]} deepest repeated={max(k[2] for k in visits)}")
