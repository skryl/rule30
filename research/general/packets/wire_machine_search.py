"""Discover programmable collisions without supplying state words or packets.

Run make wire_machine_fast from the repository root. The selected search window
specifies widths, clock and desired transformations. All A/B packets of the
chosen width are tested against candidate state words. A second, independent
integer implementation verifies the winning packets, including the boundary
with all possible unread wire pairs and all right continuations.
"""
from research import REPO_ROOT
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path
import subprocess


A = "00001000111000"
B = A + "111111"
ROOT = REPO_ROOT
SEAMS = tuple(a+b for a, b in product((A, B), repeat=2))
TRIT = {"swap01": (1, 0, 2), "swap12": (0, 2, 1), "merge": (1, 2, 1)}
SEARCH = {
    # state width, packet width, clock, operation images, latency deviations
    "nand": (11, 144, 96, {"0": (1, 1), "1": (1, 0)}, {}),
    "unary": (11, 244, 156, {"hold": (0, 1), "flip": (1, 0),
                             "set": (1, 1), "clear": (0, 0)}, {}),
    "cycle": (16, 218, 144, {"inc": (1, 2, 0), "up": (1, 2, 1), "down": (1, 0, 1)}, {}),
    "trit": (16, 326, 216, TRIT, {}),
    "weighted": (16, 326, 216, dict(TRIT, P=TRIT["swap12"], N=TRIT["swap01"]),
                 {"P": (0, 0, 1), "N": (0, -1, 0)}),
}


def cone(x, ticks):
    # Low bit at the RIGHT edge, opposite to the packed C++ kernel.
    for _ in range(ticks):
        x = (x >> 2) ^ ((x >> 1) | x)
    return x


@lru_cache(None)
def loss(last):
    baseline = cone(last << 6, 3)
    variable = 0
    for extra in range(64):
        variable |= cone((last << 6) | extra, 3) ^ baseline
    return variable.bit_length()


def advance(word):
    """The longest prefix forced in three ticks by this known word."""
    if len(word) < 6:
        return ""
    drop = loss(int(word[-6:], 2))
    sample = cone(int(word, 2) << 6, 3) % (1 << len(word))
    return f"{sample:0{len(word)}b}"[:len(word)-drop]


def certificate(state, packet, ticks, target):
    """Return the minimum known length over seams at the final tick, or -1."""
    body = "".join(A if x == "A" else B for x in packet) + state
    known = len(body)
    for prior in SEAMS:
        row = prior + body
        for _ in range(ticks//12):
            for _ in range(4):
                row = advance(row)
            if not row.startswith(prior):
                return -1
        if not row.startswith(prior + target):
            return -1
        known = min(known, len(row)-len(prior))
    return known


def state_candidates(w):
    """Enumerate prefixes that remain unchanged when one B is consumed."""
    words = [""]
    for size in range(1, w+1):
        next_words = []
        for prev in words:
            for bit in "01":
                s = prev + bit
                # H^12 reads 25 sites. When the fifth bit of s arrives,
                # the first output position of H^12(B+s) is determined.
                if size > 4 and cone(int((B+s)[-25:], 2), 12) & 1 != int(s[-5]):
                    continue
                next_words.append(s)
        words = next_words
    return [s for s in words if certificate(s, "B", 12, s) >= w]


def discover(problem, backend="auto", alternatives=False):
    w, width, ticks, actions, latency = SEARCH[problem]
    states = state_candidates(w)
    radius = int(bool(latency))
    args = [str(ROOT/"wire_machine_fast"), str(width), str(ticks), str(radius), backend]
    scan = json.loads(subprocess.check_output(args+states, text=True))
    # Index candidate edges for fast simultaneous intersection over input states.
    index = defaultdict(set)
    for j, (_, *images) in enumerate(scan["matches"]):
        for k, dst in enumerate(images):
            if dst >= 0:
                src, column = divmod(k, 2*radius+1)
                index[src, column-radius, dst].add(j)
    n = len(next(iter(actions.values())))
    for ids in permutations(range(len(states)), n):
        words = [states[i] for i in ids]
        # Both binary tasks use the same raw register readout.
        if n == 2 and [word[9] for word in words] != ["0", "1"]:
            continue
        candidates = {}
        for op, targets in actions.items():
            delays = latency.get(op, (0,)*n)
            available = set.intersection(*(index[ids[i], delays[i], ids[j]]
                                           for i, j in enumerate(targets)))
            if not available:
                break
            candidates[op] = sorted(available)
        if len(candidates) != len(actions):
            continue
        packets, choices = {}, {}
        for op, indices in candidates.items():
            targets = actions[op]
            delays = latency.get(op, (0,)*n)
            good = []
            for j in indices:
                packet = scan["matches"][j][0]
                known = [certificate(words[i], packet, ticks+12*delays[i], words[dst])
                         for i, dst in enumerate(targets)]
                if min(known) >= w:
                    good.append((packet, sum(known)))
            if not good:
                break
            # Stable tie breaks preserve the example packets. Prefer more
            # certified output on merge, and reverse order on the two
            # secondary operations of the short cycle demonstration.
            if op == "merge":
                good.sort(key=lambda item: -item[1])
            elif op in ("up", "down"):
                good.reverse()
            choices[op] = [packet for packet, _ in good]
            packets[op] = choices[op][0]
        if len(packets) == len(actions):
            result = dict(backend=scan["backend"], tested=scan["tested"], width=width,
                          ticks=ticks, candidates=len(states), states=words,
                          commands=packets, images=actions, latency_units=latency)
            if alternatives:
                result["alternatives"] = choices
            return result
    raise RuntimeError("no matching state set with verified wire seams")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=(*SEARCH, "all"), default="trit", nargs="?")
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    parser.add_argument("--alternatives", action="store_true")
    opts = parser.parse_args()
    problems = SEARCH if opts.task == "all" else (opts.task,)
    print(json.dumps({name: discover(name, opts.backend, opts.alternatives)
                      for name in problems}, indent=2))
