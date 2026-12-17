"""A fixed 13-cell detector for Bobbin's first post-pop exhaustion."""
from argparse import ArgumentParser
from itertools import product

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, MARKER
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.unison.watch_head_canal_unison import RAW, SPACE, age, digits, frame, load, offset, walk

PAD, SITE, TICK, END = 992, 328, 3380, 3850
STAMP = digits(1370, 12)
KEYS = ("", "0", "1")


def suffix(bits):
    if set(bits) - set("01"):
        raise ValueError("expected an X/Y binary word")
    # At rank five the first record alone fixes the moving suffix.
    return frame((offset(5) + age(0, load(bits))) % 64) >> (SPACE - 12)


def install(bits):
    z = MARKER | PAD << 32 | suffix(bits) << 42
    return Row(digits(z, 75), 0, LEFT)


def expected(bits, v, w):
    a = int(bits.startswith("0")) ^ v
    b = int(bool(bits)) ^ w
    return a, b, 1 - (a | b)


def replay(bits, v=0, w=0, backend="auto"):
    if any(k not in (0, 1) for k in (v, w)):
        raise ValueError("expected two switch bits")
    edits = ((768, 810),)*w + ((768, 812),)*v
    probes = [(255, 310, 21), (512, 554, 3), (768, 810, 3), (TICK+1, 339, 1)]
    requests = sorted([(t, SITE, 13) for t in range(END+1)] + probes)
    engine, rows = sample(install(bits), requests, backend, flips=edits)
    seen, data = [], []
    for (t, _, n), word in zip(requests, rows, strict=True):
        if n == 13:
            if word[:12] == STAMP:
                seen.append((t, int(word[12])))
        else:
            data.append(word)
    header, ghost, raw, west = data
    if header != RAW or bits.startswith("1") and ghost[::2] != "00":
        raise AssertionError((header, ghost))
    # The runner samples before a same-tick intervention.
    a, b = int(raw[2]) ^ v, int(raw[0]) ^ w
    value = 1 - (a | b)
    if seen != [(TICK, value)] or int(west) != 1 - value:
        raise AssertionError((seen, west, a, b))
    return engine, (a, b, value)


def checks():
    if STAMP in LEFT[::-1]*2:
        raise AssertionError("stamp on periodic plate")
    if not all(t//11 > SITE+11+t%11 for t in range(END, END+11)):
        raise AssertionError("stamp region still uncovered")
    if walk(suffix("1"), 8192) != suffix("") or walk(suffix(""), 8192) != suffix("1"):
        raise AssertionError("wrong half period")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    checks()
    for job in product(KEYS, (0, 1), (0, 1)):
        engine, result = replay(*job, backend=args.backend)
        if expected(*job) != result:
            raise AssertionError((job, result))
        print(engine, load(job[0]), "flips", *job[1:], "contacts", *result[:2], "alarm", result[2])


if __name__ == "__main__":
    main()
