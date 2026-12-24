"""Compile a cyclic program to periodic western cells and replay its full register."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from .bobbin_relay_rail_twin_gated_west_eight_command import (
    decode, inverse, token, transfer,
)


@dataclass(frozen=True)
class Phase:
    """Western cells from the nearest to the farthest."""

    lead: str
    period: str

    def launch(self, word):
        if word < 0:
            raise ValueError("expected a nonnegative eastern word")
        return Row(self.lead[::-1]+bin(word)[2:][::-1], -len(self.lead), self.period)

    def bits(self, width):
        if width < 0:
            raise ValueError("negative width")
        return (self.lead+self.period*(width//len(self.period)+1))[:width]


def compile_cycle(code, limit=None):
    """Extend every phase simultaneously, stopping at the first repeated state.

    Each coordinate is just the previous sixteen western cells. The columns
    needed from the next phase are nine places behind. No patch table is used.
    The optional search cap controls memory usage in this implementation.
    """
    state = tuple(map(token, code))
    if not state:
        raise ValueError("a cycle needs at least one command")
    rows = [bytearray(format(s, "09b"), "ascii") for s in state]
    inv = inverse()
    seen = {}
    end = 9
    while True:
        if end >= 16:
            if state in seen:
                start = seen[state]-16
                size = end-seen[state]
                while start and all(r[start-1] == r[start+size-1] for r in rows):
                    start -= 1
                return tuple(Phase(r[:start].decode(), r[start:start+size].decode())
                             for r in rows)
            if limit is not None and len(seen) >= limit:
                raise OverflowError("western profile search reached the state limit")
            seen[state] = end
        # The next phase contributes its bit at index end-9.
        state = tuple(((s << 1) & 65535) | (inv[s] ^ ((t >> 8) & 1))
                      for s, t in zip(state, state[1:]+state[:1]))
        for row, cur in zip(rows, state):
            row.append(48+(cur & 1))
        end += 1


def replay(code, word, turns, backend="auto", limit=None):
    """A single unedited Rule 30 light cone, sampled every eight ticks."""
    if turns < 0:
        raise ValueError("negative turn count")
    code = tuple(code)
    phases = compile_cycle(code, limit)
    row = phases[0].launch(word)
    width = len(row.left)+len(phases[0].lead)+16
    expected = [p.bits(width)[::-1] for p in phases]
    queries = [(8*t, -t-width, width+word.bit_length()+9*t+16)
               for t in range(turns+1)]
    engine, samples = sample(row, queries, backend)
    words = [word]
    for t, cells in enumerate(samples):
        q = t % len(code)
        if cells[:width] != expected[q]:
            raise ArithmeticError(("western phase", t))
        if int(cells[width-9:width][::-1], 2) != token(code[q]):
            raise ArithmeticError(("opcode", t))
        if int(cells[width:][::-1], 2) != words[-1]:
            raise ArithmeticError(("word", t))
        if words[-1].bit_length() != word.bit_length()+9*t:
            raise ArithmeticError(("width", t))
        if t < turns:
            words.append(transfer(code[q], words[-1]))
    return engine, phases, words


def check(code, word, turns, backend):
    engine, phases, words = replay(code, word, turns, backend, limit=1 << 18)
    recovered, initial = decode(words[-1], turns)
    if initial != word or recovered != tuple(code[t % len(code)] for t in range(turns)):
        raise ArithmeticError("history reconstruction")
    print(engine, "".join(map(str, code)), "input", word, "turns", turns,
          "prefix", len(phases[0].lead), "period", len(phases[0].period),
          "final width", words[-1].bit_length(),
          "first outputs", "".join(str(w & 1) for w in words[1:17]), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--deep", action="store_true")
    opt = parser.parse_args()
    for op in range(10):
        check((op,), 0, 32, opt.backend)
    for code in ((4, 7), (6, 8), (0, 1)):
        for w in (0, 37):
            check(code, w, 256 if opt.deep else 32, opt.backend)


if __name__ == "__main__":
    main()
