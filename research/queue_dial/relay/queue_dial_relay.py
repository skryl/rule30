"""From a Dial contact to a Canal packet with unrestricted east."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.queue_dial.overview.queue_dial import install
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, crossing, tick


def stages(width, phase, seed, steps):
    """Keep a common low part and up to six changing high bits."""
    pool = {seed}
    for t in range(steps+1):
        low = min(pool) % (1 << (width-6))
        if any(z % (1 << (width-6)) != low for z in pool):
            raise AssertionError("inconsistent prefix")
        yield width-6, low, sorted(z >> (width-6) for z in pool)
        if t == steps:
            return
        c = (CLOCK >> ((phase+t) % 13)) & 1
        if not c and any(z & 1 for z in pool):
            raise AssertionError("early 01")
        pool = {tick(z | (b << width), c) % (1 << width)
                for b in (0, 1) for z in pool}
        diff = 0
        ref = min(pool)
        for z in pool:
            diff |= z ^ ref
        if diff and width > 11:
            common = (diff & -diff).bit_length()-1
            width = max(11, min(width, common+6))
            pool = {z % (1 << width) for z in pool}


def hot():
    west = sum(((COLUMNS[40-i] >> 5) & 1) << i for i in range(40))
    rows = list(stages(59, 6, west | (49 << 40), 47))
    # The last set is included in the ordinary crossing at its tick 41.
    a, p, xs = rows[-1]
    b, q, ys = list(crossing())[41]
    if (a, p) != (b, q) or not set(xs) <= set(ys):
        raise AssertionError("no merger")
    return rows[:-1]


def cold():
    rows = list(stages(11, 5, 24, 8))
    w, p, xs = rows[-1]
    if any(p+(x << w) not in SAFE for x in xs):
        raise AssertionError("no lock")
    return rows


def certificates():
    def stage(row):
        w, x, vs = row
        return f"⟨{w},0x{x:x},[{','.join(map(str, vs))}]⟩"

    for name, rows in [("send", hot()), ("rest", cold())]:
        yield f"def {name} : Stage := {stage(rows[0])}"
        yield f"def {name}Path : List Stage :="
        tail = " ++ crossing.drop 40" if name == "send" else ""
        yield "  ["+",\n   ".join(map(stage, rows[1:]))+"]"+tail
        yield ""


def check(n, backend="auto"):
    """Check all ticks including startup at the selected western station."""
    if n < 0:
        raise ValueError("negative station")
    site = -164-41*n
    contact = 539+129*n
    through = contact+64
    windows = [(t, site, 17) for t in range(through+1)]
    for word, edit in [("1", False), ("10", False), ("1", True)]:
        name, rows = sample(install(word, True), windows, backend, flip=(17, 0) if edit else None)
        bits = "".join(x[0] for x in rows)
        first = next((t for t, x in enumerate(rows) if x.startswith("01")), None)
        if word == "1" and not edit:
            if (first != contact or bits.find("000") != contact-1 or
                    int(rows[contact][1:][::-1], 2) != PACKET):
                raise AssertionError("wrong first contact")
        elif first is not None or "000" in bits:
            raise AssertionError("spurious report")
    return name, site, contact, contact+1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    if args.certificates:
        print("\n".join(certificates()))
    else:
        name, site, packet, end = check(args.station, args.backend)
        print(f"{name} at {site}, packet at {packet}, first 000 ends at {end}")
