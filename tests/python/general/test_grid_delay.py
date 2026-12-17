"""Independent script, timing and ordinary-orbit checks for GridDelay."""

from itertools import product
import os
from pathlib import Path
import unittest

from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.weave.forward_loom_weave import field, history
from research.general.grid_delay import grid_delay as store
from research.general.grid_delay import grid_drift as drift
from research.general.grid_delay import grid_order as order


BINARY = Path(__file__).resolve().parents[3] / "orbit_fast"


def words(n):
    return map("".join, product("01", repeat=n))


def little(x):
    return int(x[::-1] or "0", 2)


def running_sum(x):
    return sum((x[:i + 1].count("1") % 2) << i for i in range(len(x)))


class DelayStoreTest(unittest.TestCase):
    def test_generated_bijection(self):
        for n in range(8):
            seen = set()
            for x in words(n):
                p = running_sum(x)
                seen.add(p)
                self.assertEqual(store.number(x), p)
                for sign in (True, False):
                    w = store.write(x, sign)
                    self.assertEqual(w.count("-"), 2 * n)
                    self.assertEqual(len(w), (1 << n) - 1 + 2 * n)
                    self.assertEqual(score(w, 0), p if sign else store.limit(x) - p)
            self.assertEqual(len(seen), 1 << n)

    def test_counter(self):
        edits = ["+10", "-1", "-01", "+11", "-11", "+1"]
        for x, u in product(words(3), repeat=2):
            w, k, probes = store.build(x, edits, u, g=3)
            balances = list(store.expected(x, edits))
            self.assertEqual(score(w, 0) - k, balances[-1] - little(u))
            self.assertEqual(balances[0], balances[3])
            self.assertEqual(balances[0], balances[5])
            self.assertEqual(probes, store.build("000", ["-00", "+0", "+00", "-00",
                                                         "+00", "-0"], "000", 3)[2])
            for i, ((t, d), z) in enumerate(zip(probes, balances)):
                head = store.build(x, edits[:i], "", 3)[0]
                f = head.count("-")
                a = len(head) - f
                self.assertEqual(d, 104895 * a + 1242 * f)
                self.assertEqual(t + 918 * z, 699 + 80163 * a + 954 * f + 918 * score(head, 0))

    def test_bank_snapshots(self):
        for x, u in product(words(3), repeat=2):
            w, k, samples = store.bank(x, u, g=4)
            p = running_sum(x)
            self.assertEqual(score(w, 0) - k, 106 * (p - little(u)))
            for j, (t, depths) in enumerate(samples):
                self.assertEqual(len(depths), 8)
                for i, d in enumerate(depths):
                    pairs = (d - 104895 * 106 * 7 - 2484 * 3) // 2484
                    actual = 699 + 80163 * 106 * 7 + 1908 * (3 + pairs) + 918 * 106 * p
                    self.assertEqual(actual - t, 97308 * (p - i))
                    self.assertEqual(pairs, j + 51 * (7 - i))

    def test_drift(self):
        self.assertEqual(len(drift.cold(drift.LAP)), 49104)
        for phase, i in enumerate(drift.SKIP):
            self.assertEqual((field("N", phase) >> (1242 - i)) & 1, 0)
        for x in words(4):
            script = drift.prelude(x)
            seed, down, hit = drift.prediction(x)
            for k in range(1, 6):
                word = script + drift.LAP * k
                t, ray, bit = list(history(word, 0))[-1]
                self.assertEqual((ray, bit), (1293, down))
                self.assertEqual(t, 699 + 26 * down + 34 * seed + (37774 - 68 * down) * k)
                self.assertEqual(drift.track(726 + 37740 * k), 725 - 11364 * k)
            if down:
                self.assertEqual(drift.track(hit), 725 - 11364 * seed)
            else:
                self.assertIsNone(hit)

    def test_geometry_without_large_rows(self):
        previous = 7
        for n in range(2, 129):
            units, gap, start = order.geometry(n)
            self.assertLess(previous, gap)
            for k in (start, start + units // 2, start + units):
                t = 701 + 37740 * k
                self.assertEqual(order.path(t), 697 - 11364 * k)
                self.assertEqual(order.path(t - 1), t - 1 + 957)
                self.assertEqual(order.path(t + 1), t + 1 + 957)
            self.assertEqual(order.path(701 + 37740 * (start - 1)), 1658 + 37740 * (start - 1))
            previous = start + units

    def test_comparison(self):
        for n in range(6):
            units, gap, start = order.geometry(n)
            for x, u in product(words(n), repeat=2):
                w = order.code(x, u)
                h = score(w, 0)
                p, q = running_sum(x), little(u)
                self.assertEqual(h, units + p - q)
                self.assertEqual((len(w), w.count("-")), (14 * units, 2 * units))
                target = order.witness(x, u)
                self.assertEqual(target is not None, p <= q)
                k = start + max(0, q - p)
                j = k - gap - units
                arrival = 699 + 37536 * units + 34 * h + 37774 * j
                self.assertEqual(arrival - 699 - 37740 * k, 34 * max(0, p - q))
                if target is not None:
                    self.assertEqual(arrival + 2, target)

    @unittest.skipUnless(BINARY.exists(), "build orbit_fast for the raw cone checks")
    def test_literal_windows(self):
        for x, u, expected in (("0", "0", "10"), ("0", "1", "11"), ("1", "0", "00"),
                               ("1", "1", "10"), ("", "", "10")):
            _, samples = order.replay(x, u, BINARY)
            self.assertEqual("".join(v for _, _, v in samples[1::2]), expected)

    @unittest.skipUnless(BINARY.exists(), "build orbit_fast for the raw cone checks")
    def test_literal_direction(self):
        for x in ("1", "11", "00"):
            _, samples = drift.replay(x, 4, BINARY)
            self.assertEqual(len(samples), 12)

    @unittest.skipUnless(BINARY.exists() and os.getenv("GRID_DELAY_LONG"),
                         "set GRID_DELAY_LONG=1 for the two-million-tick run")
    def test_literal_counter(self):
        _, gates, alarm = store.replay("", ["+1", "-1", "+1"], "", binary=BINARY)
        self.assertEqual([g[2] for g in gates], ["000", "001", "000", "001"])
        self.assertEqual(alarm, (2024717, True))


if __name__ == "__main__":
    unittest.main()
