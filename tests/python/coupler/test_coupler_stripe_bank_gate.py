from os import environ
from unittest import TestCase, skipUnless

from research.coupler.stripe_bank import coupler_stripe_bank_gate as gate
from research.general.orbits.orbits import EXE, sample


class GateTest(TestCase):
    def test_only_three_literals(self):
        for q, r, s in gate.INPUTS:
            row = gate.initial(q, r, s)
            self.assertEqual((row.start, len(row.data), row.right), (1, 122, "0"))
            self.assertEqual((row[30], row[118], row[122]), (q, r, s))
            bits = 0x42fd60f56377f6daf2ecc4c022a0a2 | q << 29 | r << 117 | s << 121
            self.assertEqual(int(row.data[::-1], 2), bits)
        with self.assertRaises(ValueError):
            gate.initial(0, 1, 2)

    def test_near_decision(self):
        near = {}
        for key in gate.INPUTS:
            row = gate.initial(*key)
            windows = [(t, 1-t, 118) for t in (44, 45, 95)]
            _, (a, b, c) = sample(row, windows, "python")
            q, r, s = key
            self.assertEqual(a[-2:], f"{1-q}{r ^ (1-q)}")
            self.assertEqual(b[-1], str(q & (1-r)))
            near[key] = b, c
        for s in (0, 1):
            self.assertEqual(near[0, 0, s], near[0, 1, s])
            self.assertNotEqual(near[1, 0, s], near[1, 1, s])

    def test_prefixes(self):
        # Synthetic small windows exercise the equality checks, including a bad data bit.
        views = {k: ("fixture", "0", "0"+str(1-int(b)), "0"+b)
                 for k, b in zip(gate.INPUTS, "00010010", strict=True)}
        self.assertEqual(gate.compare(views), "00010010")
        views[0, 1, 0] = ("fixture", "0", "11", "00")
        with self.assertRaises(AssertionError):
            gate.compare(views)

    @skipUnless(EXE.is_file() and environ.get("RULE30_LONG_GATE") == "1",
                "set RULE30_LONG_GATE=1 after make orbit_fast")
    def test_full_gate(self):
        self.assertEqual(gate.replay()[1], "00010010")
