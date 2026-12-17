"""Eight-rule source replay and a short physical rank-offset test."""
from argparse import ArgumentParser
from functools import lru_cache

from research.watch_head_canal.solo.watch_head_canal_solo import EXE, age, replay, walk

P0 = "1011"
SPACE = 128


def x(word):
    return "".join("10000000" if b == "0" else "01000000" for b in word)


def y(word):
    return "".join("00100000" if b == "0" else "00010000" for b in word)


def table(p):
    z = "0000"
    return y("0")+z, y("1")+z, x("0"), x("1"), y("0")+z, y(p)+z, "", ""


def eight(p, word, horizon):
    """Raw cyclic tag execution. After exhaustion return virtual empty visits."""
    if horizon < 0 or set(p+word)-set("01"):
        raise ValueError("binary data and nonnegative horizon required")
    app = table(p)
    tape = x(word)
    for k in range(horizon+1):
        yield tape
        if tape:
            tape = tape[1:]+(app[k % 8] if tape[0] == "1" else "")


@lru_cache(maxsize=256)
def frame(u, app=""):
    """Single appendant of length zero or one. Its framed header has period 2."""
    return walk(int("1"+app+"1", 2) << SPACE, 1+2*u)


@lru_cache(maxsize=24)
def tap(j, app=""):
    change = frame(1 << j, app) ^ frame(0, app)
    if not change:
        raise ValueError("increase SPACE")
    return change.bit_length()-1-SPACE


@lru_cache(maxsize=128)
def phase(a, target, rank, app=""):
    """Calculate only the bits of the translation affecting this tap and its east."""
    t = 0
    for j in range(1, rank+1):
        start = a+16*(max(0, j-1-3*a)//48)
        reference = (t+age(start, target)) % (2 << j)
        if not (frame(reference, app) >> (SPACE+tap(j, app))) & 1:
            t += 1 << j
    return t


def gate(word, a, r, guard, *, backend="auto", flip=False):
    """Site-zero test of a physical contact. This short fixture erases each bit."""
    if min(a, r) < 0 or a+r > 4 or len(word) < a or set(word)-set("01"):
        raise ValueError("short fixture needs 0 <= a <= word length and 0 <= a+r <= 4")
    if word[a:a+r] != "0"*r:
        raise ValueError("expected a present zero prefix before the queried offset")
    j = 3*(a+r)+1+int(guard)
    shift = phase(a, "0"*16, j)
    suffix = frame((shift+age(0, word)) % (2 << j)) >> (SPACE+tap(j))
    tick = 2*(age(a, word[a:])-age(0, word))
    engine, value, when = replay(suffix, tick, flip=flip, backend=backend)
    return engine, tick, value, when


def classify(word, a, r, backend="auto"):
    contacts = tuple(gate(word, a, r, b, backend=backend) for b in (False, True))
    h, g = (c[2] for c in contacts)
    answer = "1" if not h else "0" if g else ""
    if answer != word[a+r:a+r+1]:
        raise AssertionError(contacts)
    return contacts, answer


def generated(app, backend="auto"):
    """Pop the leading one of 10, then read the generated bit behind the old zero."""
    if app not in ("", "0", "1"):
        raise ValueError("single appendant of length zero or one required")
    word = "10"
    tick = 2*(age(1, "0"+app)-age(0, word))
    contacts = []
    for rank in (7, 8):
        t = phase(1, "0"*16, rank, app)
        suffix = frame((t+age(0, word)) % (2 << rank), app) >> (SPACE+tap(rank, app))
        contacts.append(replay(suffix, tick, backend=backend))
    h, g = (c[1] for c in contacts)
    if ("1" if not h else "0" if g else "") != app:
        raise AssertionError(contacts)
    return tick, contacts


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--p", default=P0)
    arg.add_argument("--word", default="0")
    arg.add_argument("--steps", type=int, default=40)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Eight-rule source only. Header bits", sum(map(len, table(args.p))))
    for k, tape in enumerate(eight(args.p, args.word, args.steps)):
        if k % 8 == 0 or k+2 >= args.steps or k in (30, 31):
            print(k, tape or "empty")
    print("Physical eraser. Two separate ports at command 2, offset 1")
    for word in ("1101", "1100", "110"):
        contacts, answer = classify(word, 2, 1, args.backend)
        print(word, contacts, answer or "absent")
    print("Physical append. Pop 10 and test offset 1 behind the old zero")
    for app in ("", "0", "1"):
        print(app or "no appendant", generated(app, args.backend))


if __name__ == "__main__":
    main()
