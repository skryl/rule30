"""Read the input and generated Queue command from an elapsed probe count."""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.track.singleton.track_singleton import body
from research.track.sync.track_sync import SOURCE, encode, synchronized, walk


def date(x, k, tape, retry=0):
    if len(x) > k or not tape or retry < 0:
        raise ValueError("need a generated command and a nonnegative retry")
    return ((body(tape)+2+4*retry) << (3*k))-body(x)-1


def unpack(d):
    if d <= 0:
        raise ValueError("need a positive elapsed count")
    x = ""
    while d % 8 in (1, 3):
        x += "1" if d % 8 == 1 else "0"
        d //= 8
    return x


def extract(d):
    """Exact at an original generated probe. Not a validity check."""
    x = unpack(d)
    n = d+body(x)+1
    k = 0
    while n % 8 == 0:
        k += 1
        n //= 8
    if n % 2:
        k -= 1
        b, n = "1", n-1
    else:
        b, n = "0", (n-6)//8
    while n % 8 in (4, 6):
        b += "1" if n % 8 == 6 else "0"
        n //= 8
    return x, k, b


def track_alias():
    """Opposite fates at the two first generated commands of the same table."""
    def start(w):
        x = encode(w)
        _, tape = list(SOURCE.states(x, len(x)))[-1]
        return date(x, len(x), tape)
    short = start("0")
    long = start("00100")
    m, rest = divmod(long-short, 4 << 24)
    if rest or m % 2 != 1 or unpack(long) != encode("00100"):
        raise AssertionError("missing alias")
    return m, long


def replay(backend="auto"):
    """Literal rank 4 and 7 probes on two shifted versions of the pair clock."""
    rows = []
    for x, k, tape, retries in (("1", 1, "1", (0, 13)), ("10", 2, "1", (0,))):
        seed = 3 << 127
        i = (walk(seed, 1 << (3*k+1)) ^ seed).bit_length()-1
        z = walk(seed >> i, body(x)+1)
        row = Row(bin(z)[:1:-1], 0)
        windows = [(date(x, k, tape, m), date(x, k, tape, m), 1) for m in retries]
        engine, values = sample(row, windows, backend)
        if values != ["0"]*len(retries):
            raise AssertionError("wrong physical head")
        rows.append((engine, x, k, [t for t, _, _ in windows], values))
    return rows


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Direct probe collisions on the pair clock")
    for row in replay(args.backend):
        print(*row)
    print("Eight-rule collision, raw commands and exact integer timing")
    print("Retry and common elapsed count", *track_alias())
    for w in ("00000", "00100"):
        k, b, f, t = synchronized(w)
        tape, j, v = extract(t//(f << 101))
        print("From the shared appointment and its period", tape[1::8], j, v)
        if (tape[1::8], j, v[0]) != (w, k, str(1-b)):
            raise AssertionError("wrong period decoder")


if __name__ == "__main__":
    main()
