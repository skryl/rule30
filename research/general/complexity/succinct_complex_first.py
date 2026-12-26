"""Two raw repetition words, one fixed sixteen-site first report."""
from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row

from .succinct import Copies, Join, Lit, Word, bit
from .succinct_complex import (
    RECORD, _Reader, _tile, coded_size, expand, fields, finger, quantified, sheet,
)


def mirror(word: Word) -> Word:
    """Reverse a repetition tree, retaining all copy counts."""
    todo, done = [(word, False)], []
    literals = {}
    while todo:
        x, finish = todo.pop()
        if isinstance(x, Lit):
            if x.bits not in literals:
                literals[x.bits] = Lit(x.bits[::-1])
            done.append(literals[x.bits])
        elif not finish:
            todo.append((x, True))
            if isinstance(x, Copies):
                todo.append((x.block, False))
            else:
                todo.extend(((x.right, False), (x.left, False)))
        elif isinstance(x, Copies):
            done.append(Copies(x.count, done.pop()))
        else:
            done.append(Join(done.pop(), done.pop()))
    return done.pop()


def control(data, w):
    # Omit the last zero field of the timed sheet.
    return mirror(sheet(data, w).right)


@dataclass(frozen=True)
class Supply:
    commands: int

    @cached_property
    def pad(self):
        return 13*(1+565*self.commands) % 20

    @cached_property
    def epochs(self):
        return (1+565*self.commands+3*self.pad)//20

    @cached_property
    def anchor(self):
        return 36+finger.WIDTH*self.commands+756+56*self.pad+25282

    @cached_property
    def cutoff(self):
        return 65422+672*self.epochs+168

    @cached_property
    def ending(self):
        parts = alarm.chain(5)+"0000"*self.pad+alarm.rotor.scan.MEDIUM.front+"1"
        wave = finger.PHASE[0]
        head = "".join(finger.PHASE[int(t)] for t in parts)+wave[:4]
        period = wave[4:]+wave[:4]
        n = 5821+12*(4*self.epochs+9)
        return Join(Lit(head), Join(Copies(n, Lit(period)), Lit(period[:3]+"1")))


@dataclass(frozen=True)
class Report:
    data: Word
    mask: Word

    @classmethod
    def print(cls, u: Word, v: Word):
        if u.width != v.width:
            raise ValueError("unequal record counts")
        return cls(Join(control(True, u), Supply(10*u.width).ending), control(False, v))

    @cached_property
    def supply(self):
        n, rest = divmod(self.mask.width-36, RECORD)
        if n < 0 or rest:
            raise ValueError("bad mask width")
        return Supply(10*n)

    def at(self, site):
        j = self.supply.anchor-site
        return 0 if j < 0 else bit(self.data, j) | bit(self.mask, j)

    def row(self):
        x, y = expand(self.data), expand(self.mask)
        v = "".join(max(a, b) for a, b in zip(x, y)) + x[len(y):]
        return Row(v[::-1], self.supply.anchor+1-len(v))

    def validate(self):
        """Check both raw words with a stack and one fixed-size record buffer."""
        tail = self.supply.ending
        if self.data.width != self.mask.width+tail.width:
            raise ValueError("bad data width")
        x = _Reader(mirror(self.data))
        y = _Reader(mirror(self.mask))
        if x.take(36) != finger.START or y.take(36) != "0"*36:
            raise ValueError("bad header")
        state = 2
        for _ in range(self.supply.commands//10):
            d, m = x.take(RECORD), y.take(RECORD)
            a = int(d[4*finger.WIDTH+finger.PIN])
            b = int(m[5*finger.WIDTH+finger.PIN])
            if d != _tile(True, a) or m != _tile(False, b):
                raise ValueError("bad record")
            for c in fields(a, b):
                state = finger.UPDATE[int(c)][state]
        reference = _Reader(mirror(tail))
        for i in range(0, tail.width, RECORD):
            width = min(RECORD, tail.width-i)
            if x.take(width) != reference.take(width):
                raise ValueError("bad closing supply")
        return int(state != 2)

    def replay(self, backend="auto"):
        if not EXE.is_file() or backend not in ("auto", "avx512", "avx2"):
            raise RuntimeError("build orbit_fast and select AVX-512 or AVX2")
        x = self.row()
        engine, t = first(x, alarm.BELL, self.supply.cutoff, backend, site=alarm.LEFT)
        if engine not in ("avx512", "avx2") or t is None:
            raise RuntimeError("missing first report or AVX backend")
        _, (word, output) = sample(x, [(t, alarm.LEFT-1, 16), (t+1, alarm.LEFT, 1)], engine)
        return engine, t, word, int(output)


def main():
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2"), default="auto")
    parser.add_argument("--long", action="store_true", help="also replay a four-record data change")
    args = parser.parse_args()
    p = Report.print(*quantified("x", [("all", "x")]).words())
    print("Coded sheet sizes", coded_size(p.data), coded_size(p.mask))
    cases = [("1", "0"), ("1", "1")]
    if args.long:
        cases.extend([("0010", "1111"), ("0000", "1111")])
    for x, y in cases:
        panel = Report.print(Lit(x), Lit(y))
        result = panel.replay(args.backend)
        print(x, y, result, flush=True)
        if result[-1] != panel.validate():
            raise ArithmeticError("unexpected report")


if __name__ == "__main__":
    main()
