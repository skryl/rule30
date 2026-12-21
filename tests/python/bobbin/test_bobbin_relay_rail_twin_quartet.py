from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_quartet import (
    MARKERS, PULSE, RAISE, WORDS, decode, initial, observe, ports,
)
from research.general.orbits.orbits import EXE, sample


class TestQuartet(TestCase):
    def test_all_gates(self):
        expected = {"S": "ADCB", "T": "CDBA", "C": "DCAB", "M": "BABC"}
        for data, flag in product(range(2), repeat=2):
            label = "ABCD"[2*data+flag]
            for op, answers in expected.items():
                row = initial(op, data, flag)
                end = (int(op == "C" and label == "D"), answers["ABCD".index(label)])
                self.assertEqual(observe(row, op)[1], [(0, label), end])

    def test_fields(self):
        rows = [initial("TCS", *bits) for bits in product(range(2), repeat=2)]
        self.assertEqual(len({(x.left, x.start) for x in rows}), 1)
        self.assertEqual(int(rows[0].data, 2) ^ int(rows[2].data, 2), 4)
        changed = int(rows[0].data, 2) ^ int(rows[1].data, 2)
        self.assertGreater(changed, 0)
        self.assertEqual(changed >> 1223, 0)
        self.assertEqual(changed % 2**103, 0)
        self.assertEqual(changed, int(rows[2].data, 2) ^ int(rows[3].data, 2))

    def test_periodic_carry(self):
        if not EXE.is_file():
            self.skipTest("build orbit_fast to replay the full period")
        program = "C"*16
        row = initial("", 1, 1, "C")
        self.assertEqual(len(row.left), 15*690)
        _, states = observe(row, program)
        self.assertEqual(states, [((i+3)//4, "DBCA"[i % 4]) for i in range(17)])
        # Read the actual incoming raw word on the orbit at each boundary.
        checkpoints = [(t, t-n-689, 690) for t, n in ports(program)]
        _, values = sample(row, checkpoints)
        self.assertEqual({int(s, 2) for s in values}, {WORDS["C"][0]})

    def test_write_by_label(self):
        if not EXE.is_file():
            self.skipTest("build orbit_fast for the synchronized words")
        for data, flag in product(range(2), repeat=2):
            label = "ABCD"[2*data+flag]
            rows = []
            for condition, program in RAISE.items():
                row = initial(program, data, flag)
                rows.append(row)
                self.assertEqual(ports(program)[-1], (2241, 3033))
                self.assertEqual(observe(row, program)[1][-1], (int(label == condition), label))
            self.assertEqual(len({x.data for x in rows}), 4)
            self.assertEqual(len({(x.start, x.left, x.data[-1223:]) for x in rows}), 1)

    def test_decoding_and_invalid(self):
        for name, variants in MARKERS.items():
            for end in variants:
                trace = PULSE[::-1]*3+PULSE[::-1][:10]+end
                self.assertEqual(decode(trace), (3, name))
                self.assertIsNone(decode(trace[:-1]))
        with self.assertRaises(ValueError):
            initial("S", 0, 2)
        with self.assertRaises(ValueError):
            initial("S", 0, 0, "")
        with self.assertRaises(ValueError):
            ports("Q")
