"""Single-bit register, conditional stops, and a late diagnostic pulse."""

from research.copper_guard.harbor.copper_guard_harbor import BLOCK, LEFT
from research.copper_guard.harbor_twin.copper_guard_harbor_twin import initial
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

# Each string gives the operation on register states 0 and 1.
MENU = {"00": 0, "01": 3, "0H": 1, "10": 18,
        "11": 22, "1H": 14, "H0": 2, "H1": 6}
STREAM = (492, 251, 39, 328, 369, 69, 362)


def register(b):
    if b not in (0, 1):
        raise ValueError("expected one register bit")
    return 0x173 + 512*b


def command(q):
    if q not in range(512):
        raise ValueError("expected a nine-bit operand")
    answer = ""
    for b in (0, 1):
        z = register(b) + (q << 10)
        for i in range(10):
            z = (2*z + (i != 9)) ^ (z | (z >> 1))
        answer += {0x173: "0", 0x373: "1", 0x273: "H"}[z % 1024]
    return answer


def sealed(b, d=1, tail="0"):
    if d not in (1, 2, 3, 5, 6, 7):
        raise ValueError("sites 32 and 33 may not both be low")
    z = BLOCK + (d << 31) + register(b) - register(0)
    return Row(f"{z:034b}"[::-1], 1, LEFT, tail)


def observe(x, through, *, pulse=None, backend="auto"):
    """The optional late pulse is a diagnostic flip, after sampling."""
    if pulse is not None and (pulse < 0 or pulse % 10):
        raise ValueError("expected a ten-tick boundary")
    edit = None if pulse is None else (pulse, 10)
    used, hit = first(x, "00", through, backend, site=1, vertical=True, flip=edit)
    probes = [(t, 1, 19) for t in range(0, through + 1, 10)]
    _, rows = sample(x, probes, backend, flip=edit)
    waiting, predicted = None, None
    log = []
    for (t, _, _), bits in zip(probes, rows):
        v = int(bits[::-1], 2)
        if waiting is not None and v % 1024 != waiting:
            raise AssertionError(("wrong register", t, waiting, v % 1024))
        if waiting == 0x273:
            break
        if t == pulse:
            if (v >> 9) & 1:
                raise AssertionError("register already high")
            v ^= 512
        b, q = (v >> 9) & 1, v >> 10
        if v % 1024 != register(b):
            raise AssertionError(("bad start", t, v % 1024))
        op = command(q)
        log.append((b, q, op))
        if op[b] == "H":
            waiting = 0x273
            if t + 26 <= through:
                predicted = t + 26
        else:
            waiting = register(int(op[b]))
    if predicted != hit:
        raise AssertionError(("wrong detector time", predicted, hit))
    return used, hit, log


if __name__ == "__main__":
    for b in (0, 1):
        used, hit, log = observe(initial(b), 20000)
        print(f"{used} ordinary B={b}, first 00 {hit}, last operations {log[-5:]}")
    for tick in (16560, 17560, 20000):
        used, hit, log = observe(initial(0), tick + 90, pulse=tick)
        print(f"{used} diagnostic at {tick}, first 00 {hit}, "
              f"operands {tuple(q for _, q, _ in log[-7:])}")
