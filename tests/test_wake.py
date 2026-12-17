"""Cross-check the rolling packet register, its kernel fixtures and its gates."""
import unittest

from research.general.packets.relay import ROOT
from research.general.rule30.rule30 import Row
from research.general.wake import wake


class Wake(unittest.TestCase):
    def test_certificates_and_lean_table(self):
        wake.verify()
        src = (ROOT/"Rule30/Wake.lean").read_text()
        self.assertIn(wake.lean_codes(), src)
        for f, tap in enumerate(wake.TAPS):
            index = f if f < 15 else "_"
            truth = f"{f:04b}"[::-1]
            self.assertIn(f"  | {index} => {tap} -- {truth}", src)

    def test_ordinary_seed_reaches_all_histories(self):
        # A binary de Bruijn cycle visits every five-bit window.
        word = "0000010001100101001110101101111100000"
        trace = list(wake.replay(word))
        self.assertEqual(len(trace), len(word)+1)
        self.assertEqual({row["state"] for row in trace}, set(range(32)))
        for k, row in enumerate(trace):
            self.assertEqual((row["tick"], row["site"]), (780+156*k, -440-88*k))
            self.assertEqual(row["visible"], 1)
            self.assertEqual(row["history"], ("00000"+word[:k])[-5:])
            a, b = map(int, row["history"][-2:])
            c = int((word+"0")[k])
            self.assertEqual(row["next"], ("hold", "set")[c])
            self.assertEqual(row["gates"], tuple((f >> (2*a+b)) & 1 for f in range(16)))
            self.assertEqual(row["nand"], int(not (a and b)))
            self.assertEqual(row["nand_result"], int(not (row["nand"] and c)))
            self.assertEqual(row["right"], int(a or not b))
            self.assertEqual(row["right_result"], int(row["right"] or not c))

    def test_scaled_register(self):
        warm, words, delay = wake.scale(5)
        self.assertEqual((warm, delay), (5, 5))
        self.assertEqual(words, {x: i for i, x in enumerate(wake.CODES)})
        # At depth nine the three-tick suffix bound sometimes needs refinement.
        warm, words, delay = wake.scale(9)
        self.assertEqual((warm, len(words), delay), (11, 1772, 13))
        self.assertEqual(set(words.values()), set(range(512)))
        bits = "100001110101011"
        ops = ["hold"]*warm + [wake.NAMES[int(b)] for b in bits]
        seed = wake.BIT.seed(1, ops)
        y = wake.evolve(wake.packed(seed.data), len(ops)*wake.TICKS)
        self.assertEqual(words[y & ((1 << 528)-1)], int(bits[-9:], 2))

    def test_forgetting(self):
        self.assertEqual(wake.forgetting({0: (0, 1), 1: (0, 1)}), 1)
        # A toggle cannot forget the initial state.
        self.assertIsNone(wake.forgetting({0: (0, 1), 1: (1, 0)}))

    def test_archive(self):
        # Same final five bits. Only the larger observed block distinguishes
        # the earlier inputs, which the external inverse recovers as gate 10.
        words = ("011100011", "100100011")
        for word in words:
            block = wake.archive(word)
            self.assertEqual(len(block), (5+len(word))*244)
            self.assertEqual(wake.pop(block), wake.archive(word[:-1]))
            banks = list(wake.history(block))
            self.assertEqual(banks, [r["gates"] for r in wake.replay(word)][::-1])
            self.assertEqual("".join(str(g[10]) for g in reversed(banks[:-1])), word)
        self.assertEqual(wake.archive(words[0])[:200], wake.archive(words[1])[:200])
        self.assertNotEqual(wake.archive(words[0]), wake.archive(words[1]))
        with self.assertRaises(ValueError):
            wake.pop(wake.archive(""))

    def test_blank_and_invalid_input(self):
        self.assertEqual([row["history"] for row in wake.replay("")], ["00000"])
        with self.assertRaises(ValueError):
            list(wake.replay("012"))

    def test_arbitrary_right_context(self):
        bank = wake.bank()
        commands = ["set", "hold", "set", "set", "hold", "hold", "set", "set"]
        for tail in ("1", "01001", "1110110001"):
            visits = list(bank.replay(23, commands, right=tail))
            self.assertEqual([row["state"] for row in visits],
                             [23, 15, 30, 29, 27, 22, 12, 25, 19])

    def test_single_cell_controls_next_gate(self):
        # Use the independent scalar light cone. Both probes are sensitive
        # exactly when the pending packet is SET. Its decoded bit stays 1.
        for c, command in enumerate(("hold", "set")):
            seed = wake.bank().seed(22, [command], right="10111")
            for link in (wake.NAND, wake.RIGHT):
                t = link.source_tick
                delay = link.result_tick - t
                lo = min(link.result_site-delay, -88-(156-t))
                hi = max(link.result_site+delay, -78+(156-t))
                mid = list(seed.cone(lo, hi, t))[-1]
                outcomes = []
                for b in (0, 1):
                    changed = list(mid)
                    changed[link.source_site-lo] = b
                    row = Row("".join(map(str, changed)), lo)
                    bit = list(row.cone(-88, -78, 156-t))[-1]
                    self.assertEqual("".join(map(str, bit)), wake.BIT.states[1])
                    at = link.result_site
                    outcomes.append(list(row.cone(at, at, delay))[-1][0])
                self.assertEqual(outcomes, [(link.gate >> (2*b+c)) & 1 for b in (0, 1)])
                self.assertEqual(outcomes[0] != outcomes[1], bool(c))
