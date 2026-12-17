"""Two independently surviving admissions, direct all-time event checks."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port.double_relay_port import PERIOD
from research.double_relay.port_admission.double_relay_port_admission import (LABELS, _reference, crossings, cycle, install, point,
                                         pulses, replay, rotate, source, waiting)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Local(unittest.TestCase):
    def test_orders(self):
        self.assertEqual([waiting(z)+"1" for z in LABELS[1:]], ["00101", "000101", "01", "1"])
        self.assertNotEqual(waiting("11"), waiting("01")+waiting("10"))
        for z in LABELS[1:]:
            choices = []
            for _ in range(4):
                choices.append(z)
                z = rotate(z)
            self.assertEqual(set(choices), set(LABELS[1:]))
            self.assertEqual(z, choices[0])

    def test_tables(self):
        for d in words(5):
            self.assertEqual(len(source(len(d)).rules), len(d)+9)
            steps = cycle(d)+cycle("0"*len(d))*3
            for z in LABELS[1:]:
                state = LABELS.index(z)
                observed = [state]
                for step in steps:
                    state = step[state]
                    observed.append(state)
                self.assertEqual(observed, list(_reference(d, z, len(steps)+1)))
                self.assertEqual(LABELS[state], z)

    def test_invalid(self):
        for d, j, which in (("", 0, "A"), ("01", 2, "B"), ("0", 0, "C")):
            with self.assertRaises(ValueError):
                point(d, j, which)
        with self.assertRaises(ValueError):
            replay("1", 7, "01", remove="A")


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_ordered_crossing(self):
        x = replay("1", 13)
        a = replay("1", 13, remove="A")
        b = replay("1", 13, remove="B")
        self.assertEqual(crossings(x, 1), ((1, 1, 1),))
        self.assertEqual(crossings(a, 1), ((0, 1, 1),))
        self.assertEqual(crossings(b, 1), ((1, 0, 1),))
        self.assertEqual(pulses(x), (66778, 79910))
        self.assertEqual(pulses(a), (60212, 73344))
        self.assertEqual(pulses(b), (53646,))
        for edited, pos in ((a, 4), (b, 5)):
            self.assertEqual(edited.written[:pos+1], x.written[:pos+1])
            self.assertEqual(edited.events[:pos], x.events[:pos])
            self.assertEqual((x.pin[pos], edited.pin[pos]), (1, 0))

    def test_all_triples(self):
        seen = set()
        rows = []
        for pair in LABELS[1:]:
            trace = replay("01", 10, pair)
            seen.update(crossings(trace, 2))
            rows.append(install("01", 10, pair).row)
        self.assertEqual(len(seen), 8)
        for row in rows:
            self.assertEqual(row.data[:-82], rows[0].data[:-82])
            self.assertEqual((row.start, row.left, row.right), (rows[0].start, "0", "0"))

    def test_generated_pair(self):
        trace = replay("", 18)
        self.assertEqual(pulses(trace), tuple(PERIOD*n+1118 for n in (6, 8, 13)))
        self.assertEqual((trace.station[1], trace.station[10]), (2, 3))


if __name__ == "__main__":
    unittest.main()
