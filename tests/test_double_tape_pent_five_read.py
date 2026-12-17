"""Full-stream checks for the phase-free five-way column."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port.double_relay_port import PERIOD, intervention
from research.double_relay.port_alternate.double_relay_port_alternate import install
from research.double_tape_pent.overview.double_tape_pent import install as row, table, tape
from research.double_tape_pent.five_read.double_tape_pent_five_read import column, events, heads, observe
from research.general.orbits.orbits import EXE


class Scanner(unittest.TestCase):
    def test_alignment(self):
        for q in range(5):
            data = ["1"]*4873
            data[404-101*q] = "0"
            data[-1] = "0"
            for pad in (0, 17, 101, 1602):
                self.assertEqual(list(events(iter(["0"]*pad+data))), [(4872+pad, q)])
            self.assertEqual(list(events(data[:-1])), [])
            data[-1-429] = "0"
            self.assertEqual(list(events(data)), [])

    def test_reject(self):
        with self.assertRaises(ValueError):
            list(events("001?10"))
        with self.assertRaises(ValueError):
            column(None, 0)
        with self.assertRaises(ValueError):
            column(None, 2, flip=(2, -301))


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_mixed(self):
        outputs = (0, 1, 2, 3, 4, 4, 2, 0)
        lower = tape([table((q,)*5) for q in outputs+(3,)])
        bits = column(row(lower, 1), PERIOD*len(outputs))
        expected = [(PERIOD*i+6069, q) for i, q in enumerate(outputs)]
        self.assertEqual(list(events(bits)), expected)
        for i, q in enumerate(outputs):
            start = PERIOD*i
            slot = start+1601-101*q
            self.assertEqual(bits[slot], "0")
            self.assertEqual(bits[slot+101:start+1703:101], "1"*(q+1))
            self.assertNotEqual(bits[start+5968], bits[start+6069])
        # Stronger than the simulated rows. Corrupt all unconstrained prefixes.
        for pattern in ("0", "1", "1001011"):
            raw = list(bits)
            for i, q in enumerate(outputs):
                start, length = PERIOD*i, 1601-101*q
                raw[start:start+length] = (pattern*length)[:length]
            self.assertEqual(list(events(raw)), expected)

    def test_selector_and_cut(self):
        part = install("00", "1", 11)
        for edit, text in ((None, "11001011001"), (6, "11001110010"), (5, "11000------")):
            with self.subTest(edit=edit):
                hits = observe(part, edit=edit)
                self.assertEqual(heads(hits), text)
                changes = () if edit is None else (intervention(edit),)
                labels = part.labels(flips=changes)[1:]
                self.assertEqual(hits, [(PERIOD*i+6069, q) for i, q in enumerate(labels)])
                self.assertEqual([t for t, q in hits if q == 0],
                                 list(range(38899, part.end, PERIOD)) if edit == 5 else [])


if __name__ == "__main__":
    unittest.main()
