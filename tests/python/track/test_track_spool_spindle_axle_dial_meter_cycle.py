"""Same-orbit signed branches, retained count and live one-cell switching."""

import unittest
from itertools import product

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter_cycle as cycle


def run(w, b):
    count = 0
    for f, d, sign in w:
        b = f >> (2*b+d) & 1
        count += sign*b
    if count < 0:
        raise ValueError("deadline precondition violated")
    return count, b


class Cycle(unittest.TestCase):
    def test_prewind(self):
        for ticks, post in [(12, False), (192, False), (2184, False), (24, True)]:
            final = "110010100111000101000010011"
            word = cycle.rewind(final, ticks, post=post)
            x = int(word[::-1], 2)
            n = len(word)
            if post:
                x |= (cycle.ZERO | cycle.SEAM << 26) << n
            for t in range(ticks):
                if not post and t % 12 == 0:
                    x = (x % (1 << n)) | cycle.SEAM << n
                x ^= x >> 1 | x >> 2
            self.assertEqual(cycle.bits(x % (1 << n), n), final)
        with self.assertRaises(ValueError):
            cycle.unit(15, 1, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full serial tests")
    def test_exact_nonmodular(self):
        # Counts 0 and 4 coincide modulo four. Only zero passes the branch.
        block = [(12, 0, 1)]*4+[(15, 0, 0)]
        tests = [block, [(3, 0, 0)], [(12, 0, 1), (12, 0, -1)]]
        for b in range(2):
            x = cycle.layout(f"00{b}00", "1", tests, [])
            t = cycle.observe(x)
            self.assertEqual((t.generated, t.controllers), (b, (b, 1-b, b, b)))
            self.assertEqual(t.visits[0], (0, b, 3*b))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full serial tests")
    def test_repeated_register(self):
        for mode, pair in product(range(2), range(4)):
            x = cycle.layout("00100", "1", [], [(12, 0, 1)]*2, mode=mode, pair=pair)
            t = cycle.observe(x)
            self.assertEqual(t.controllers, (1,))
            for k in range(3):
                pin = mode ^ (k == 2)
                self.assertEqual(t.visits[k], (pair, pin, pair ^ (3*pin)))
                pair = (pair+1) % 4 if mode else 3-pair

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for causal replay")
    def test_one_site(self):
        tests = [[(12, 0, 1), (15, 0, 0)], [(3, 0, 0)]]
        final = [(12, 0, 1)]*3
        x = cycle.layout("00100", "1", tests, final)
        t = cycle.observe(x)
        self.assertEqual(t.controllers, (1, 0, 1))
        self.assertEqual(t.visits, ((0, 0, 0), (3, 0, 3), (0, 0, 0), (3, 1, 0)))
        for i in range(4):
            tick = x.start+192*i+29
            changed = cycle.observe(x, flip=(tick, tick+10))
            self.assertEqual(changed.visits[:i], t.visits[:i])
            old, raw, new = t.visits[i]
            self.assertEqual(changed.visits[i], (old, raw, 3-new))
            for k in range(i+1, 4):
                old = (old+1) % 4
                pin = int(k < 3)
                self.assertEqual(changed.visits[k], (old, pin, old ^ (3*pin)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for mixed tests")
    def test_signed_serial(self):
        tests = [[(6, 1, 1), (10, 0, -1), (15, 1, 0)], [], [(6, 1, 0)]]
        final = [(6, 1, 1), (15, 0, 1)]
        for b in range(2):
            x = cycle.layout(f"00{b}00", "1", tests, final, mode=1)
            trace = cycle.observe(x)
            controls = [b]
            for block in tests:
                n, active = run(block, controls[-1])
                controls.append(int(not n and active))
            self.assertEqual(trace.controllers, tuple(controls))
            n, active = run(final, controls[-1])
            for k in range(n+1):
                pin = 1 ^ (k == n and active)
                self.assertEqual(trace.visits[k], (k, pin, k ^ (3*pin)))


if __name__ == "__main__":
    unittest.main()
