"""Two or three physical register bits moving two sites left every four Rule 30 ticks."""
from research import REPO_ROOT
import argparse
from functools import reduce
from itertools import product
import json
from pathlib import Path
import subprocess

from research.general.rule30.rule30 import Row, binary

ROOT = REPO_ROOT


def advance(word):
    """One Rule 30 step over a finite dependency cone."""
    return "".join(str(int(a) ^ (int(b) | int(c))) for a, b, c in zip(word, word[1:], word[2:]))


def advance_four(word):
    for _ in range(4):
        word = advance(word)
    return word


def undo(control, desired):
    """Prepend a command, reconstructing the initial sites to its left."""
    history = control+"01110"+"00"
    result = []
    for bit in reversed(desired):
        origin = str(int(bit) ^ int(advance_four("0"+history)))
        history = origin+history[:-1]
        result.append(origin)
    return "".join(reversed(result))+control+"01110"


def compile_program(code):
    return reduce(lambda s, c: undo(c, s), reversed(binary(code)), "")


def seed(bits, mode="counter", code="", right="0"):
    if len(binary(bits)) != 2:
        raise ValueError("expected two bits XY")
    prefix, tail = {"counter": ("1110", "0100"), "cnot": ("", "1110"),
                    "program": (compile_program(code), "0")}[mode]
    return Row(prefix+bits[0]+"110"+bits[1], -len(prefix), tail[::-1], right)


def act(bits, control):
    x, y = map(int, bits)
    return f"{x ^ (1-int(control))}{y ^ (1-x)}"


def replay(bits, mode="counter", rounds=8, right="0", code="", edit=None):
    """Yield checkpoint samples, optionally changing a single cell after reading it."""
    row = seed(bits, mode, code, right)
    if mode == "program":
        rounds = len(code)
    else:
        code = ("0" if mode == "counter" else "1")*rounds
    if rounds < 0:
        raise ValueError("expected nonnegative rounds")
    if edit and (edit[0] not in "XYZ" or not 0 <= int(edit[1:]) < rounds):
        raise ValueError("unknown intervention")
    end = 4*rounds
    origin = -2*rounds-6-end
    state = sum(row[j] << (j-origin) for j in range(origin, end+5))

    def read(offset, n):
        return "".join(str((state >> (offset+i-origin-t)) & 1) for i in range(n))

    for t in range(end+1):
        k, phase = divmod(t, 4)
        site = -2*k
        if phase == 0:
            word = read(site, 5)
            xy = word[0]+word[-1]
            cmd = read(site-6, 6) if k < rounds else None
            flip = edit[0] if edit and int(edit[1:]) == k else None
            event = dict(k=k, tick=t, site=site, word=word, xy=xy, command=cmd, xor=None,
                         flip=flip, value=int(xy[0])+2*int(xy[1]))
            if k == rounds:
                yield event
            if flip in ("X", "Y"):
                state ^= 1 << (site+(0 if flip=="X" else 4)-origin-t)
        elif phase == 2:
            event["xor"] = int(read(site+2, 1))
            yield event
            if flip == "Z":
                state ^= 1 << (site+2-origin-t)
        state ^= (state >> 1) | (state >> 2)


def three_seed(bits, right="0"):
    """Eight ticks load three individually writable inputs onto taps spaced four apart."""
    if len(binary(bits)) != 3:
        raise ValueError("expected three bits ABD")
    a, b, d = bits
    return Row(a+"1"+b+"100"+str(1-int(d))+"100000", 0, "0111", right)


def three_replay(bits, rounds=8, right="0"):
    """Use the reference light cone for a three-bit run."""
    if rounds < 0:
        raise ValueError("expected nonnegative rounds")
    initial = three_seed(bits, right)
    left = -4-2*rounds
    for tick, row in enumerate(initial.cone(left, 4, 8+4*rounds)):
        if tick < 8 or tick % 4:
            continue
        k = (tick-8)//4
        site = -4-2*k
        word = "".join(map(str, row[site-left:site-left+9]))
        yield dict(k=k, tick=tick, site=site, word=word, abd=word[::4],
                   value=int(word[4])+2*int(word[8]))


def three_act(bits):
    a, b, d = map(int, bits)
    return f"{a}{b ^ (1-a)}{d ^ a ^ b}"


def toffoli_seed(bits, right="0"):
    if len(binary(bits)) != 3:
        raise ValueError("expected three bits ABD")
    a, b, d = bits
    return Row(a+"1"+b+"0"+d+"010000", 0, "0010", right)


def toffoli_replay(bits, rounds=8, right="0"):
    """Decode the same moving window on a single Rule 30 orbit."""
    if rounds < 0:
        raise ValueError("expected nonnegative rounds")
    initial = toffoli_seed(bits, right)
    left = -4-2*rounds
    for tick, row in enumerate(initial.cone(left, 2, 8+4*rounds)):
        if tick < 8 or tick % 4:
            continue
        k = (tick-8)//4
        site = -4-2*k
        w = row[site-left:site-left+7]
        a, b, d = w[0], 1 ^ w[5] ^ w[6], w[4] | (w[0] & (1 ^ w[5]))
        yield dict(k=k, tick=tick, site=site, word="".join(map(str, w)), abd=f"{a}{b}{d}")


def discover(backend="auto"):
    """Native rectangular-state search, checked here with literal physical rows."""
    result = json.loads(subprocess.check_output([str(ROOT/"moving_fast"), "15", "12", backend]))
    for tail, patch, image in result["hits"]:
        for x, y, u, v in product("01", repeat=4):
            initial = Row(patch.replace("X", x).replace("Y", y)+u+v, 0, tail[::-1])
            xy = format(int(image[int(x+y, 2)]), "02b")
            expected = tail+patch.replace("X", xy[0]).replace("Y", xy[1])
            final = list(initial.cone(-len(tail)-2, len(patch)-3, 4))[-1]
            if "".join(map(str, final)) != expected:
                raise AssertionError((tail, patch, image, initial))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00")
    parser.add_argument("--mode", choices=("counter", "cnot", "program", "three", "toffoli"), default="counter")
    parser.add_argument("--code", default="00101101")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--right", default="0")
    parser.add_argument("--edit", help="flip register cell X, Y or scratch bit Z, e.g. Z2")
    parser.add_argument("--discover", action="store_true")
    args = parser.parse_args()
    if args.discover:
        print(json.dumps(discover()))
    elif args.mode in ("three", "toffoli"):
        if args.edit:
            parser.error("checkpoint edits are only supported for two-bit modes")
        run = three_replay if args.mode == "three" else toffoli_replay
        for entry in run(args.bits, args.rounds, args.right):
            print(json.dumps(entry))
    else:
        for entry in replay(args.bits, args.mode, args.rounds, args.right, args.code, args.edit):
            print(json.dumps(entry))
