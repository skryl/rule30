"""Independent checks of the finite action table and read schedule."""
import unittest

from research.general.actions import actions


class ActionTests(unittest.TestCase):
    def test_all_keys(self):
        for key in range(8192):
            table = [actions.apply(key, q) for q in range(16)]
            self.assertEqual(sorted(table), list(range(16)))
            self.assertEqual(actions.signature(table), key)
            # The last table has the parity of C on each slice A = 0, 1.
            parity = sum((out >> 2) & 1 for out in table[:4]) % 2
            for a in (0, 1):
                self.assertEqual(sum(out >> 3 for out in table[a:8:2]) % 2, parity)

    def test_schedule(self):
        keys = [4096, 1, 4096, 1]
        first = {4096: 4612, 4097: 4446, 6145: 15352, 6144: 9522}
        ticks = actions.schedule(first, keys)
        self.assertEqual(ticks, [0, 70148, 135518, 211960, 271666])
        for q in range(16):
            v = q
            for key, t in zip(keys, ticks[1:]):
                r = actions.row(q)
                for _ in range(t % actions.PERIOD):
                    r = actions.step(r)
                v = actions.apply(key, v)
                self.assertEqual(actions.read(r), v)
            self.assertEqual(v, q ^ ((q & 4) << 1))


if __name__ == "__main__":
    unittest.main()
