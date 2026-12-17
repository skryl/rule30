from collections import deque
from unittest import TestCase

from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import HIGH, LOW, WIDTH, follow, frame, rows, seed, trial
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, sweep


def add(bits, k=1):
    return "".join(f"{(int(bits[i:i+2], 2)+k)%4:02b}" for i in range(0, len(bits), 2))


class TestCounter(TestCase):
    def test_independent_inputs(self):
        def changed(a, b):
            return {i for i, (x, y) in enumerate(zip(frame(a), frame(b))) if x != y}
        high = changed("00", "10")
        low = changed("00", "01")
        self.assertEqual((len(high), len(low)), (2, 1020))
        self.assertFalse(high & low)
        self.assertEqual(high, changed("01", "11"))
        self.assertEqual(low, changed("10", "11"))
        self.assertEqual(len(seed("00011011")), 15320*4+7659)

    def test_raw_pages(self):
        for bits in ("", "10", "00011011", "101111010000"):
            n = len(bits)//2
            q = deque(seed(bits))
            t = sweep(q, 0)
            first = q.copy()
            for k in range(8):
                i = (k+1) % 4
                self.assertEqual(t % 5, PHASES[i])
                self.assertEqual(len(q), WIDTH*n+(7659, 7698, 7673, 7600)[i])
                self.assertEqual((t+LOW[i]) % 5, 2)
                self.assertEqual((t+HIGH[i]) % 5, 2)
                direct = q.copy()
                end, obs = follow(q, t, n, i)
                self.assertEqual(obs, (t, i, add(bits, k)))
                self.assertEqual(sweep(direct, t), end)
                self.assertEqual(direct, q)
                t = end
                if k % 4 == 3:
                    self.assertEqual(q, first)
                    self.assertEqual(t, 15320*n+7659+((k+1)//4)*(51060*n+30630))

    def test_counterfactuals(self):
        # Fresh branch on each trial, both sides of the tested cell occupied.
        for old in ("00", "01", "10", "11"):
            for k in range(4):
                for new in ("00", "01", "10", "11"):
                    self.assertEqual(trial("10"+old+"01", k, 1, new), add(new))

    def test_live_and_changed(self):
        self.assertEqual([r.pairs for r in rows("11")], ["11", "00", "01", "10", "11"])
        self.assertEqual(trial("11", 4, 0, "10"), "11")
        self.assertEqual(trial("11", 4, 0, "01"), "10")

    def test_invalid(self):
        for bits in ("1", "ab"):
            with self.assertRaises(ValueError):
                list(rows(bits))
        for args in ((-1, 0, "00"), (0, -1, "00"), (1, 1, "00"), (0, 0, "1")):
            with self.assertRaises(ValueError):
                trial("00", *args)
