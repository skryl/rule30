"""Exact suffix checks for the five-register board and the nonlinear relay."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector import panel
from research.general.orbits.orbits import EXE, suffix
from research.general.rule30.rule30 import Row

MASK = ((62, 61, 60, 63), (47, 45, 44, 46), (37, 39, 38, 36), (1, 3, 2, 0))
PERIOD = 1048576


def machine(g, z, u, v, w, extra=""):
    return Row(extra+f"{w}{v}{u}"+panel(0, 0, 0, 1, 0, g, z).data, start=-38-len(extra))


def check_machine(backend="auto", rounds=9):
    """Each observed register starts the next cycle with its current physical value."""
    dates = [8192*m+t for m in range(rounds) for t in (0, 1, 194, 278, 652, 988)]
    dates.append(8192*rounds)
    for values in product(range(2), repeat=5):
        row = machine(*values)
        engine, samples = suffix(row, [(t, t-38, 5) for t in dates], backend)
        data = {t: tuple(map(int, s[::-1])) for t, s in zip(dates, samples)}
        for m in range(rounds):
            t = 8192*m
            g, z, u, v, w = data[t]
            key = data[t+1][1]
            control = data[t+194][3]
            if (key, control) != (z ^ g, v ^ (g & u)):
                raise AssertionError("address or Toffoli")
            if data[t+278][4] != w ^ (u if g and z else v):
                raise AssertionError("nonlinear read")
            if data[t+652][2:4] != (u ^ key, v ^ (1-key)):
                raise AssertionError("two distinct writes")
            if data[t+988][4] != w ^ (u if key else v):
                raise AssertionError("read after write")
            if data[t+8192] != (1-g, key, u ^ key, v ^ 1 ^ key ^ ((1-g) & u),
                                w ^ 1 ^ ((1-z) & control)):
                raise AssertionError("state transition")
        if rounds >= 8 and data[8192*8] != values:
            raise AssertionError("return")
    return engine, 32, rounds


def emit(s, a, b, d, wait):
    """Truth table at the launch time before any wait."""
    for _ in range(wait % 8):
        s, a, b, d = 1-s, 1-a, b ^ (s | a), d ^ (a | b)
    return d ^ (s & int(a == b))


def decode(a, b, d, wait):
    return emit(0, a, b, d, wait)+2*emit(1, a, b, d, wait)


def paired(mask):
    return machine(0, 0, 0, 0, 1, f"{mask:06b}"[::-1])


def history(row, launches, length, backend):
    dates = [start+j for start in launches for j in range(length)]
    engine, rows = suffix(row, [(t, t+row.start, len(row.data)) for t in dates], backend)
    return engine, {t: int(s, 2) for t, s in zip(dates, rows)}


def follow(hist, start, stages, ray=38):
    """Read each real launch, guard, decoded pair and physical output."""
    now = start
    records = []
    for n in range(stages):
        i = ray + 3*n
        s, a, b, d = ((hist[now] >> j) & 1 for j in range(i, i+4))
        wait = 0
        while hist[now+wait] >> (i-1) & 1:
            wait += 1
        table = decode(a, b, d, wait)
        finish = now+wait+2
        result = hist[finish] >> (i+3) & 1
        if result != table >> s & 1:
            raise AssertionError("relay output")
        records.append((s, table, wait, result))
        now = finish
    return records


def discover(backend="auto"):
    """Exhaust all six program pins of one fixed controller."""
    found = {}
    for mask in range(64):
        engine, hist = history(paired(mask), (988, 9180), 128, backend)
        high, low = (follow(hist, t, 2) for t in (988, 9180))
        if (high[0][0], low[0][0]) != (1, 0):
            raise AssertionError("wrong launch order")
        if all(p[1] == q[1] for p, q in zip(high, low)):
            key = high[0][1], high[1][1]
            found.setdefault(key, []).append(mask)
    for u, v in product(range(4), repeat=2):
        if MASK[u][v] not in found.get((u, v), ()):
            raise AssertionError(("missing table", u, v))
    return engine, len(found), sum(map(len, found.values()))


def check_pairs(backend="auto", rounds=2):
    if rounds < 1:
        raise ValueError("need at least one launch pair")
    dates = [PERIOD*m+t for m in range(rounds) for t in (988, 9180)]
    for u, v in product(range(4), repeat=2):
        mask = MASK[u][v]
        engine, hist = history(paired(mask), dates, 128, backend)
        for j, t in enumerate(dates):
            s = 1-j % 2
            first, second = follow(hist, t, 2)
            y = u >> s & 1
            if first != (s, u, 1, y):
                raise AssertionError(("first", first, u, s))
            if second != (y, v, second[2], v >> y & 1) or second[2] > 2:
                raise AssertionError(("second", second, v, y))
            if u in (1, 2):
                i, a, b = ((mask >> j) & 1 for j in (3, 1, 0))
                expected = 1 ^ b ^ (int(s == i) & (a ^ i))
                if second[2] != 1-s or hist[t+6-s] >> 44 & 1 != expected:
                    raise AssertionError("literal selector")
    return engine, 16, rounds


def check_burst(backend="auto"):
    """Pack the local 10-bit regions with disjoint 64-tick cones."""
    dates = (2, 4, 8, 16, 32, 33, 64)
    block = 139
    raw = "".join("1"+f"{w:010b}"[::-1]+"0"*128 for w in range(1024))
    engine, data = suffix(Row(raw, start=0), [(t, t, len(raw)) for t in dates], backend)
    frames = dict(zip(dates, data))
    for w in range(1024):
        c, a, b, d, e, f, _, _, _, _ = map(int, f"{w:010b}")
        first = c & int(a == b)
        second = first & int(f == (a & (d | e)))

        def word(t):
            start = block*w+1
            return int(frames[t][start:start+10][::-1], 2)

        for t, j in ((2, 6), (4, 5), (8, 3), (16, 2)):
            if word(t) >> j != (w >> j) ^ first:
                raise AssertionError(("short operation", t, w))
        if word(32) != w ^ second or word(64) != w:
            raise AssertionError(("fifth gate or restoration", w))
        last = int(frames[32][block*w]) ^ int(bool(word(32) & 3))
        if int(frames[33][block*w]) != last:
            raise AssertionError("western handoff")
    return engine, 1024


def calibrate(values, tables, backend="auto"):
    """Each adjustment is made on an initial row during setup, before final replay."""
    if not tables:
        raise ValueError("nonempty table list required")
    width = 3*len(tables)
    row = machine(*values, extra="0"*(width-1)+"1")
    return calibrate_from(row, 988, 38, tables, backend)


def calibrate_from(row, now, ray, tables, backend):
    bits = list(row.data[::-1])

    def image():
        return Row("".join(bits[::-1]), start=1-len(bits))

    for n, table in enumerate(tables):
        i = ray+3*n
        _, hist = history(image(), [now], i+1, backend)
        wait = 0
        while hist[now+wait] >> (i-1) & 1:
            wait += 1
        a = hist[now] >> (i+1) & 1
        target = [(b, d) for b, d in product(range(2), repeat=2)
                  if decode(a, b, d, wait) == table]
        if len(target) != 1:
            raise AssertionError("noninvertible alternatives")
        for j, value in enumerate(target[0], i+2):
            _, hist = history(image(), [now], 1, backend)
            if hist[now] >> j & 1 != value:
                bits[j] = str(1-int(bits[j]))
        now += wait+2
    return image(), now


def check_program(tables, backend="auto"):
    """Replay all tables on the final unmodified orbit."""
    row, end = calibrate((1, 0, 1, 1, 0), tables, backend)
    engine, trace = history(row, [988], end-988+1, backend)
    records = follow(trace, 988, len(tables))
    if [r[1] for r in records] != tables:
        raise AssertionError("different tables")
    if end > 988+len(tables)*(40+3*len(tables)):
        raise AssertionError("late")
    return engine, len(tables), end


def check_tapes(tables, backend="auto"):
    """Calibrate either launch and check both launch pairs on each final orbit."""
    last = []
    for i, a, b, choice in product(range(2), repeat=4):
        original = paired(36+8*i+2*a+b)
        width = 3*len(tables)
        row = Row("0"*width+original.data, start=original.start-width)
        begin = 993 if choice else 9186
        row, end = calibrate_from(row, begin, 44, tables, backend)
        if row.data[width:] != original.data:
            raise AssertionError("changed controller")
        engine, hist = history(row, [988, 9180], end-begin+10, backend)
        high, low = (follow(hist, t, 2) for t in (988, 9180))
        for s, pair in enumerate((low, high)):
            finish = 993 if s else 9186
            result = 1 ^ b ^ (int(s == i) & (a ^ i))
            if (pair[0][0], pair[1][2], pair[1][3]) != (s, 1-s, result):
                raise AssertionError("address or timing")
            if s == choice:
                records = follow(hist, finish, len(tables), 44)
                if [r[1] for r in records] != tables:
                    raise AssertionError("suffix command")
                if end != finish+sum(2+r[2] for r in records):
                    raise AssertionError("suffix date")
        if [r[1] for r in high] != [r[1] for r in low]:
            raise AssertionError("first two tables changed")
        last.append(end)
    return engine, len(last), len(tables), max(last)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if not EXE.is_file():
        cli.error("build orbit_fast")
    print("Machine", check_machine(args.backend))
    print("Local ten-bit regions", check_burst(args.backend))
    print("Calibrated relay", check_program([0, 1, 1, 2, 3, 0, 2, 1]*2, args.backend))
    print("Repeated pairs found", discover(args.backend))
    print("Paired launches", check_pairs(args.backend))
    print("Extended tapes", check_tapes([2, 1, 0, 3, 1, 2, 1, 1], args.backend))
