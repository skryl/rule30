"""Independent source replay and date arithmetic for Dial Drain."""
from argparse import ArgumentParser
from collections import deque

TABLE = ("001", "010", "")


def pad(n):
    return 5017+1066*(1+28*64**n)


def setup(xs, ys, p):
    if p < 0 or any(x not in "01" for x in xs+ys):
        raise ValueError("invalid padding or nonbinary input")
    pairs = "".join("000100" if x == "1" else "100000" for x in xs)
    return pairs+"100"*(p+1)+"".join("0"+y+"0" for y in ys)


def value(xs):
    return sum(int(x) << (6*i) for i, x in enumerate(xs))


def initial(raw):
    return 2*((1 << len(raw))-1+int(raw[::-1], 2))+5


def replay(xs, ys, p):
    raw = setup(xs, ys, p)
    q = deque(raw)
    decoys, persistent = len(xs)+p+1, ys.count("1")
    stop = len(raw)+3*decoys-1
    base = initial(setup("0"*len(xs), "0"*len(ys), p))
    for i in range(stop+1+6*persistent):
        if i == len(raw) and "".join(q) != "001"*decoys+"010"*persistent:
            raise AssertionError("wrong generation")
        if i == stop and "".join(q) != "1"+"010"*persistent:
            raise AssertionError("last decoy")
        if i > stop and (i-stop-1) % 3 == 0 and "".join(q) != "010"*persistent:
            raise AssertionError("failed regeneration")
        if q.popleft() == "1":
            q.extend(TABLE[i % 3])
    if "".join(q) != "010"*persistent:
        raise AssertionError("incorrect drain")
    if persistent:
        return None
    t = (9 << stop)-initial(raw)
    if t+14*value(xs) != (9 << stop)-base:
        raise AssertionError("timing offset")
    return 1066*t


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", default="")
    parser.add_argument("--flags", default="0000")
    args = parser.parse_args()
    p = pad(len(args.digits))
    t = replay(args.digits, args.flags, p)
    print(f"{p+len(args.digits)+1} generated decoys")
    print("productive" if t is None else f"terminal launch tick has {t.bit_length()} binary digits")
