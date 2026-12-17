import unittest
from itertools import product

from research.canal.climb_relay.canal_climb_relay import prepare, replay
from research.forward_loom_braid.relay.forward_loom_braid_relay import TABLE


class TestRelay(unittest.TestCase):
    def test_common_prefix(self):
        p = prepare(["nor"]+["keep"]*11, "0"*11)
        self.assertEqual((p.start, p.port), (2881, 2707))
        base = p.seed(0, 0)
        for d, b in product(range(2), repeat=2):
            x = p.seed(d, b)
            self.assertEqual([i for i in range(1, p.start+15) if base[i] != x[i]],
                             [p.start+r for r, v in [(0, b), (13, d)] if v])
            observed = replay(p, d, b, "0010110", "1100")
            self.assertEqual(observed[1:], (0, (None, None)) if d or b else (1, (8774, 8787)))

    def test_last_read_and_veto(self):
        for mode, c, b in product(TABLE, range(2), range(2)):
            p = prepare(["keep"]*11+[mode], "0"*10+str(b), c)
            for d in range(2):
                _, value, signals = replay(p, d, 0, "1110", "011")
                self.assertEqual(value, (TABLE[mode] >> (2*d+b)) & 1)
                self.assertEqual(signals[0] is not None, value == c)
            _, value, signals = replay(p, 1, 0, "010101", "011", veto=True)
            self.assertEqual(signals[0] is not None, value != c)

    def test_longer_mixed(self):
        p = prepare(list(TABLE)*7, "101"*9, 0)
        self.assertEqual(p.n, 50)
        for d, b in product(range(2), repeat=2):
            replay(p, d, b, "1001011", "01")

    def test_reference_backend(self):
        p = prepare(["or"]*12, "0"*11, backend="python")
        for b in range(2):
            self.assertEqual(replay(p, 0, b, backend="python")[1:],
                             replay(p, 0, b)[1:])

    def test_arity(self):
        for k, n in [(1, 0), (12, 12), (28, 11), (13, 12)]:
            with self.assertRaises(ValueError):
                prepare(["nor"]*k, "0"*n)
