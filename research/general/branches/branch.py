"""Run a chain of conditional polynomial tests on a single Rule 30 row."""
from research import REPO_ROOT
import argparse
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from research.general.orbits.orbits import sample
from research.general.polynomials.polynomial import parse
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.general.zero.zero_test import H, GUARD, INVERSE, TRIT, drive, wire

INVERSE_EXE = REPO_ROOT.joinpath("preload_fast")


def restore(ticks, target, border):
    size = (len(target)+7)//8
    data = bytearray(packed(target.zfill(8*size)).to_bytes(size, "big"))
    for t in reversed(range(ticks)):
        pair = border[t % len(border)]
        for j, byte in enumerate(data):
            data[j] = INVERSE[(pair << 8)+byte]
            pair = data[j] & 3
    return f"{int.from_bytes(data, 'big'):0{8*size}b}"[::-1][-len(target):]


@lru_cache(maxsize=32)
def preload(ticks, target, backend="auto"):
    if not target:
        return ""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(ticks, target, drive())
    border = "".join(map(str, drive()))
    result = subprocess.run([INVERSE_EXE, backend], input=f"{ticks}\n{border}\n{target}\n",
                            check=True, capture_output=True, text=True)
    name, data = result.stdout.splitlines()
    if len(data) != len(target) or backend not in ("auto", name):
        raise AssertionError("invalid inverse scan")
    return data


def stage(low, high):
    """Enable low on trit 0 and high on trit 1. Both scores must be nonnegative."""
    pair = "A"+low+"A"+high
    program = pair*3+"BMB"
    slot = (18*len(program)+31)//32
    packet = H+GUARD+wire(program+" "*(32*slot-18*len(program)))
    return packet, 384*slot+36


def encode(stages, initial, future="", backend="auto", right="0", repeats=None):
    """Prepare all stages without computing or predicting a branch."""
    if initial not in (0, 1):
        raise ValueError("a binary initial state is required")
    if repeats is not None:
        if repeats <= 0 or not stages or future:
            raise ValueError("repeat a nonempty program without a final continuation")
        # Truncate the infinite left driver after all consumed stages.
        # No more distant site influences any of these checkpoints.
        stages = stages*repeats
        data = ""
    else:
        data = GUARD[-24:]+wire(future)
    for packet, ticks in reversed(stages):
        data = preload(ticks, data, backend)+packet
    return Row(data+TRIT.states[initial], -len(data), "0", right)


def replay(stages, initial, future="", backend="auto", right="0", repeats=None):
    row = encode(stages, initial, future, backend, right, repeats)
    if repeats is not None:
        stages = stages*repeats
    tick = site = 0
    windows = [(0, 0, 16)]
    for packet, duration in stages:
        tick += duration
        site += duration-len(packet)
        windows.append((tick, site, 16))
    tail = GUARD[-24:]+wire(future)
    if repeats is None:
        windows.append((tick, site-len(tail), len(tail)))
    name, raw = sample(row, windows, backend)
    if repeats is None:
        assert raw.pop() == tail
        windows.pop()
    out = []
    for (t, j, _), word in zip(windows, raw, strict=True):
        trit = TRIT.states.index(word)
        assert trit == int(word[8])
        out.append(dict(tick=t, site=j+8, flag=trit, raw=word))
    return dict(backend=name, cells=len(row.data), samples=out)


def compile_program(pairs, inputs):
    return [stage(parse(left).squared().program(inputs), parse(right).squared().program(inputs))
            for left, right in pairs]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--if", dest="pairs", action="append", nargs=2, required=True,
                        metavar=("WHEN_ZERO", "WHEN_ONE"), help="repeat to add another conditional test")
    parser.add_argument("--input", dest="bindings", action="append", default=[], help="name=signs")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--repeat", type=int, help="number of rounds to sample from the infinite program")
    parser.add_argument("--future", default="", help="optional final packet list over ABMPN")
    parser.add_argument("--backend", choices=["auto","avx512","avx2","scalar","python"], default="auto")
    args = parser.parse_args()
    try:
        inputs = dict(b.split("=", 1) for b in args.bindings)
        stages = compile_program(args.pairs, inputs)
        print(json.dumps(replay(stages, args.initial, args.future, args.backend, repeats=args.repeat), indent=2))
    except (SyntaxError, ValueError, KeyError) as e:
        parser.error(str(e))
