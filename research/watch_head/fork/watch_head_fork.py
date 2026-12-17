"""Rule 30 timing forks, with a preloaded control path and a surviving countdown."""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from subprocess import run
from typing import Sequence

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.chip import watch_head_chip as chip

Script = Sequence[chip.Program]
PRELOAD = REPO_ROOT.joinpath("preload_fast")


def nominal(stage: chip.Program) -> int:
    if len(stage) % 2 != 1:
        raise ValueError("each comparison uses an odd, positive number of instructions")
    return 668+1351*(len(stage)//2)


def compare_at(n: int, k: int) -> chip.Program:
    """The incoming bit must be 0. Exactly one true operand, at index n+k."""
    if not 0 <= k <= n:
        raise ValueError("expected 0 <= k <= n")
    return [(6, 0)]*(n+k)+[(6, 1)]+[(6, 0)]*(n-k)


def amplify(m: int, f: int, d: int) -> chip.Program:
    """The count is 0 if the instruction succeeds, m+1 otherwise."""
    if m < 0:
        raise ValueError("negative amplifier radius")
    return [(f, d)]+[(6, 0)]*m+[(0, 0)]*m


def _table() -> list[int]:
    out = []
    for key in range(1024):
        pair = key >> 8
        for i in reversed(range(8)):
            pair = pair*2+(((key >> i) & 1) ^ int(bool(pair & 3)))
        out.append(pair & 255)
    return out


_INVERSE = _table()


def undo(ticks: int, target: str, border: str, backend: str) -> str:
    if backend != "python" and (backend != "auto" or PRELOAD.is_file()):
        task = run([PRELOAD, backend], input=f"{ticks} {border} {target}\n",
                   text=True, check=True, capture_output=True)
        name, past = task.stdout.splitlines()
        if len(past) != len(target) or backend not in ("auto", name):
            raise RuntimeError("invalid output from preload_fast")
        return past
    # Bytes, high rays first. Top two bits at the cut are known at each step.
    size = (len(target)+7)//8
    data = bytearray(int(target.zfill(8*size)[::-1], 2).to_bytes(size, "big"))
    for t in reversed(range(ticks)):
        pair = int(border[t % len(border)])
        for j, byte in enumerate(data):
            data[j] = _INVERSE[(pair << 8)+byte]
            pair = data[j] & 3
    return f"{int.from_bytes(data, 'big'):0{8*size}b}"[::-1][-len(target):]


@lru_cache(maxsize=32)
def _period(back: int) -> str:
    return chip.field(chip.PACE*15, (8-back) % 15)[0]


@lru_cache(maxsize=24)
def rewind(raw: str, back: int, ticks: int, border: str, backend: str) -> str:
    """Rewind the finite suffix, preserving exact periodic tails.

    If the lowest 2*ticks inverted rays agree with the canonical earlier
    tail, extending that tail to the left evolves correctly on every
    omitted ray by the light-cone bound. Trim only complete periods.
    """
    period = len(chip.LEFT)
    count = (2*ticks+period-1)//period
    while True:
        text = _period(back % 15)*count+raw
        initial = undo(ticks, text, border, backend)
        expected = _period((back+ticks) % 15)*count
        if initial[:2*ticks] == expected[:2*ticks]:
            break
        if count*period >= 235*ticks:
            raise AssertionError("failure to synchronize with the fixed tail")
        count *= 2
    while count and not initial.startswith(expected[:count*period]):
        count -= 1
    return initial[count*period:]


def rail(ticks: int) -> str:
    """The nominal upper pair at t uses phase 8-ticks+t."""
    return "".join(str(chip.BELTS[(8-ticks+r) % 15] & 3) for r in range(15))


def lower(stages: Script, final: chip.Program = (), backend: str = "auto") -> str:
    """Compile from the far end. No selector or verdict is an argument."""
    raw = chip.install(final).data[:-5]
    back = 0
    for stage in reversed(stages):
        ticks = nominal(stage)
        top = chip.install(stage).data[-5-962*len(stage):-5]
        raw = rewind(raw, back, 1, "3", backend)+"1100"
        back += 1
        raw = rewind(raw, back, ticks, rail(ticks), backend)+top
        back += ticks
    padding = chip.field(chip.PACE*((13*back) % 15), (8-back) % 15)
    if padding[1] != 8:
        raise AssertionError("wrong exterior phase")
    return padding[0]+raw


def install(stages: Script, initial: int = 0, final: chip.Program = (),
            backend: str = "auto") -> Row:
    if initial not in (0, 1):
        raise ValueError("expected a literal incoming bit")
    raw = lower(stages, final, backend)
    return Row(raw+f"010{int(initial)}1", -len(raw), chip.LEFT, "0")


@dataclass(frozen=True)
class Fork:
    start: int
    test: int
    ray: int
    source: int
    last: int
    amount: int

    @property
    def flag(self) -> int:
        return int(self.amount == 0)

    @property
    def release(self) -> int:
        return self.test+15*self.amount+1

    @property
    def site(self) -> int:
        return self.test+self.ray


def replay(stages: Script, initial: int = 0, final: chip.Program = (),
           backend: str = "auto", *, toggle: int | None = None
           ) -> tuple[str, list[Fork], int]:
    """Check all stage starts, instructions, countdowns and terminal launch.

    One sample call executes one ordinary orbit. An explicit toggle requests
    a separate diagnostic orbit, changing one zero result after its write.
    """
    if toggle is not None and not 0 <= toggle < len(stages):
        raise ValueError("expected a valid comparison index for the flip")
    x = install(stages, initial, final)
    checks = []
    flip = None
    events = []
    t = j = 0
    q = int(initial)

    def expect(tick: int, ray: int, word: str):
        checks.append(((tick, ray+tick, len(word)), word))

    def jobs(program: chip.Program, t: int, j: int, v: int):
        # The previous marker was already observed, even when we change it.
        for f, d in program:
            v = (f >> (v+2*d)) & 1
            expect(t+510, j-729, f"010{v}1")
            t += 683-15*v
            j -= 962
            expect(t, j, f"010{v}1")
        return t, j, v

    expect(0, 0, f"010{q}1")
    for i, stage in enumerate(stages):
        expect(t, j-962*len(stage), chip.install(stage).data[-5-962*len(stage):-5])
        end, j, out = jobs(stage, t, j, q)
        test = t+nominal(stage)
        if end < test:
            raise ValueError(f"stage {i} has negative final balance")
        event = Fork(t, test, j, q, out, (end-test)//15)
        events.append(event)
        for r in range(event.amount+1):
            p, z = r % 2, int(r == event.amount)
            b = test+15*r
            expect(b, j-10, f"{196+16*p:010b}"[::-1]+f"0{z}")
            expect(b+1, j-4, f"010{z}1")
            if toggle == i:
                flip = (b+1, j+b)
                break
            expect(b+5, j-9, f"{p}0{p | (1-z)}")
            expect(b+6, j-9, str((1-p) & (1-z)))
        t, j, q = test+1, j-4, event.flag ^ int(toggle == i)
    low = chip.install(final)
    expect(t, j+low.start-len(chip.LEFT), cone(low, low.start-len(chip.LEFT), 0))
    _, _, out = jobs(final, t, j, q)
    checks.sort(key=lambda item: item[0][0])
    engine, words = sample(x, [w for w, _ in checks], backend, flip=flip)
    for (w, expected), observed in zip(checks, words, strict=True):
        if observed != expected:
            raise AssertionError(("wrong physical cells", w, expected[:100], observed[:100]))
    return engine, events, out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=4, help="comparison radius")
    parser.add_argument("k", type=int, nargs="?", default=3, help="first count, 0..n")
    parser.add_argument("m", type=int, nargs="?", default=1, help="AND amplifier radius")
    parser.add_argument("--data", type=int, choices=(0, 1), default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--toggle", type=int, choices=(0, 1), help="flip a result diagnostically")
    args = parser.parse_args()
    script = [compare_at(args.n, args.k), amplify(args.m, 8, args.data)]
    engine, events, out = replay(script, final=[(6, 1)], toggle=args.toggle, backend=args.backend)
    print(engine, "unmodified" if args.toggle is None else "diagnostic copy")
    print("  start input last count   write    site flag release")
    for f in events:
        print(f"{f.start:7} {f.source:5} {f.last:4} {f.amount:5} {f.test+1:7}"
              f" {f.site:7} {f.flag:4} {f.release:7}")
    print("Final XOR with 1 gives", out)
