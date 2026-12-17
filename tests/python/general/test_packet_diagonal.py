import itertools
import unittest

from research.forward.overview.forward_gate import command
from research.general.packet_diagonal.packet_diagonal import (
    BLOCK, PASSES, WORDS, active, cap, marked, mismatch, passes, physical,
    pop, replay, rewrite, turn, undo,
)


class PacketDiagonalTests(unittest.TestCase):
    def test_adapters(self):
        for length in range(5):
            for w in itertools.product(range(4), repeat=length):
                p = bytes(w)
                self.assertEqual(undo(turn(p)), p)
                self.assertTrue(active(p + cap(p)))
                self.assertEqual(len(cap(p)), 2)

    def test_fields(self):
        for c, w in enumerate(WORDS):
            self.assertEqual(len(w), BLOCK)
            self.assertEqual(w[0], 3)
            self.assertEqual(w[125] & 1, c & 1)
            self.assertEqual(w[70] >> 1, c >> 1)
            for i, d in enumerate(w):
                if d != WORDS[c ^ 1][i]:
                    self.assertTrue(124 <= i <= 182)
                if d != WORDS[c ^ 2][i]:
                    self.assertTrue(70 <= i <= 76)

    def test_prefix_substitution(self):
        for x, c in itertools.product(range(2), range(4)):
            p = bytes((x, c, c, x, 3, 0, x))
            p += cap(p)
            r = rewrite(p, x, c)
            self.assertTrue(active(r))
            self.assertEqual(pop(r), (p, x, c))
            rest = (0, 2, 3, 1)
            self.assertEqual(passes(p + marked(x, (c,) + rest)),
                             r + marked((c >> x) & 1, rest))

    def test_gates(self):
        prefix = bytes((2, 3))
        for f, x, y in itertools.product(range(16), range(2), range(2)):
            c = command(f, y)
            t = passes(prefix + marked(x, [c, 1]))
            self.assertEqual(t[2+BLOCK] & 1, (f >> (2*x+y)) & 1)

    def test_arbitrary_target_and_exterior(self):
        for x, b, a, d in itertools.product(range(2), repeat=4):
            p = bytes([3, 0, 2, 2, 1, x])
            p += cap(p)
            word = p + marked(x, [command(7, b)])
            t = word + bytes([2*a+d, 1, 1, 0, 2, 0])
            end = passes(t)
            self.assertTrue(active(end[:len(word)]))
            self.assertEqual(end[len(word)] & 1, d ^ (x & b))

    def test_geometric_motion(self):
        for x in (0, 1):
            for cycle in ((1,), (0, 1, 2, 3), (1, 3, 2)):
                seen = list(replay(cycle, x, 6))
                for a, b in zip(seen, seen[1:]):
                    self.assertEqual(a.next_boundary, b.boundary)
                    if a.stage:
                        self.assertEqual(b.boundary - a.boundary,
                                         BLOCK + 4*(a.register-b.register))

    def test_actual_single_site_switch(self):
        commands = (1,)*7
        for x, k in itertools.product((0, 1), range(4)):
            scan = PASSES*k
            n = 2+BLOCK*k
            at = physical(x, commands, scan)
            changed = physical(x, commands, scan, flip=k)
            self.assertEqual(changed, at[:n] + bytes([at[n] ^ 1]) + at[n+1:])
            if k:
                self.assertEqual(physical(x, commands, scan-1, flip=k),
                                 physical(x, commands, scan-1))
            for m in (1, 2):
                later = physical(x, commands, scan+m*PASSES, flip=k)
                self.assertEqual(later, passes(changed, m*PASSES))
                original = physical(x, commands, scan+m*PASSES)
                self.assertEqual(abs(mismatch(later, BLOCK)-mismatch(original, BLOCK)), 4)


if __name__ == "__main__":
    unittest.main()
