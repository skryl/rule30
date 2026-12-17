"""Find candidate certificates for periodic words, for Lean to check independently.

Examples:
    python3 -m research center_certificate 10000000 --depth 12
    python3 -m research center_certificate 1000000000 --depth 12 --twice

Time and space grow exponentially with the prefix depth. For long words
the number of possible responses can itself grow exponentially.
"""

import argparse
from functools import lru_cache


class Prefixes:
    def __init__(self, depth: int):
        self.depth = depth
        self.size = size = 1 << depth
        self.full = (1 << size) - 1
        # A neighborhood consists of the input, the prefix and a free bit.
        all_inputs = (1 << (4 * size)) - 1
        zero = [all_inputs // ((1 << (1 << k)) + 1) for k in range(depth + 2)]
        self.layers = []
        for k in reversed(range(depth)):
            idle = zero[k + 1] & zero[k + 2]
            active = all_inputs ^ idle
            self.layers.append((1 << k, idle, zero[k] & active, active & ~zero[k]))
        self.even = [mask & ((1 << (2 * size)) - 1) for mask in zero[:-1]]
        self.expand = all_inputs // self.full

    @lru_cache(maxsize=4096)
    def pre(self, bit: int, target: int) -> int:
        """Require both choices of the exterior bit to lead to target."""
        states = self.expand * target
        for shift, idle, low, high in self.layers:
            states = (states & idle) | ((states >> shift) & low) | ((states << shift) & high)
        states &= states >> (2 * self.size)
        states = (states >> bit) & self.even[0]
        for k in range(self.depth):
            states = (states | (states >> (1 << k))) & self.even[k + 1]
        return states

    def sweep(self, word: str, response: int, prior: int, active: int) -> int:
        for j in reversed(range(len(word))):
            bit = int(word[j])
            prior = self.pre(bit, prior)
            active = self.pre(bit, active)
            if not bit:
                # Even states have a low right neighbor, odd states a high one.
                active &= (1 + ((response >> j) & 1)) * (self.full // 3)
            active |= prior
        return active

    def certificate(self, word: str) -> list[tuple[int, int]] | None:
        # During a run of zeros, the right neighbor stays high once high.
        choices = [0]
        for j, bit in enumerate(word):
            if bit == "0":
                choices = [
                    q | (reply << j)
                    for q in choices
                    for reply in range((q >> (j - 1)) & 1 if j else 0, 2)
                ]
        covered = 0
        levels = []
        while covered != self.full:
            best = None
            for q in choices:
                active = self.full
                depth = 0
                while (new := self.sweep(word, q, covered, active)) != active:
                    active = new
                    depth += 1
                enlarged = covered | active
                score = (enlarged.bit_count(), -depth, q, enlarged)
                if enlarged != covered and (best is None or score > best):
                    best = score
            if best is None:
                return None
            _, negative_depth, q, covered = best
            levels.append((q, -negative_depth))
        return levels


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--depth", type=int, default=8, help="right prefix width in cells")
    parser.add_argument("--twice", action="store_true", help="allow the response to take two periods")
    args = parser.parse_args()
    if not args.word or set(args.word) - set("01"):
        parser.error("expected a nonempty binary word")
    if args.depth < 1:
        parser.error("expected positive depth")
    table = Prefixes(args.depth)
    result = table.certificate(args.word * (2 if args.twice else 1))
    if result is None:
        print("Inconclusive at this depth and block length.")
        return
    print(f'⟨"{args.word}", {args.depth}, {str(args.twice).lower()}, {result}⟩')


if __name__ == "__main__":
    main()
