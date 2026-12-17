"""Bounded queues, isolated input controls, and the sparse post-drain detector."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    BELL_PACKET, CLOSED_PACKET, CLOSED_TARGET, DRAIN_TARGET, GAP, GATE_TARGETS, PHASE,
    REFERENCE_TARGET,
    SPAN, TAPS, TARGET, WORDS, flight, probe_starts, replay, step,
    sweep_site, sweep_starts, western,
)


class StrikeGridFifo(unittest.TestCase):
    def test_step(self):
        for b in (0, 1):
            self.assertEqual(step("11", b), "1")
            self.assertEqual(step("0", b), "")
            self.assertEqual(step("", b), "")
        self.assertEqual(step("1", 0), "11")
        self.assertEqual(step("1", 1), "0")
        for word, b in (("10", 1), ("0", 2)):
            with self.assertRaises(ValueError):
                step(word, b)
        with self.assertRaises(ValueError):
            western(closed=True, bell=True)
        with self.assertRaises(ValueError):
            replay("x")

    def test_flights(self):
        for closed, drain, table in ((False, False, TARGET), (True, False, CLOSED_TARGET),
                                     (False, True, DRAIN_TARGET),
                                     (True, True, REFERENCE_TARGET)):
            for i, target in enumerate(table):
                first, second, last = flight(i, closed, drain)
                self.assertEqual(first == 0, i == 1)
                self.assertEqual(second == 0, i == 1)
                self.assertEqual(last, PHASE[target])
        self.assertEqual(len({flight(i, drain=True)[0] for i in range(5)}), 5)
        self.assertEqual(len({flight(i, drain=True)[1] for i in range(5)}), 5)
        self.assertEqual(CLOSED_PACKET[WORDS.index("1")], 4)
        self.assertEqual(BELL_PACKET[WORDS.index("")], 1)

    def test_gates(self):
        for gate, table in GATE_TARGETS.items():
            for i, target in enumerate(table):
                a, b, v = flight(i, drain=True, gate=gate)
                self.assertEqual(a == 0, i == 1)
                self.assertEqual(b == 0, i == 1)
                self.assertEqual(v, PHASE[target])
            for raw in (0, 1):
                self.assertEqual(table[2*raw], 0 if gate[raw] == "1" else 3)
        with self.assertRaises(ValueError):
            replay("", guard=1)
        with self.assertRaises(ValueError):
            replay("", drain=True, gate="0")

    def test_sweep(self):
        self.assertEqual([sweep_site(t) for t in (69555, 69556, 593844, 1642420)],
                         [-524288, -17, -8, -8])
        self.assertEqual(list(sweep_starts("1"+"0"*524287)), [])
        self.assertEqual(list(sweep_starts("1"+"0"*524288)), [0])
        self.assertEqual(list(sweep_starts("11"+"0"*524286+"10")), [1])

    def test_sparse(self):
        data = ["0"]*SPAN
        highs = [d+t for d in (0, GAP) for t in TAPS]
        for t in highs:
            data[t] = "1"
        self.assertEqual(list(probe_starts("".join(data))), [0])
        for t in highs+[486, GAP+486]:
            changed = data.copy()
            changed[t] = str(1-int(changed[t]))
            self.assertEqual(list(probe_starts("".join(changed))), [])
        self.assertEqual(list(probe_starts("".join(data[:-1]))), [])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_drain(self):
        # Same command and packet 3. The initial rows differ only at site 9.
        a = replay("", 5, drain=True, scan=True, sweep=True)[1]
        b = replay("01", 5, drain=True)[1]
        self.assertEqual([s.before for s in a], ["11", "1", "0", "", ""])
        self.assertEqual([s.label for s in a], [3, 2, 4, 1, 1])
        self.assertEqual([s.pulse for s in a], [False]*3+[True]*2)
        self.assertEqual([s.before for s in b], ["11", "1", "11", "1", "11"])
        self.assertFalse(any(s.pulse for s in b))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_guard(self):
        # Hold once around the two-slot loop, then force a drain.
        a = replay("", 6, drain=True, guard=1, gate="11")[1]
        self.assertEqual([s.before for s in a], ["11", "1", "11", "1", "0", ""])
        self.assertEqual([s.pulse for s in a], [False]*5+[True])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_reference(self):
        a = replay("001", 3, initial="0", closed=True, drain=True)[1]
        b = replay("001", 3, initial="1", closed=True, drain=True)[1]
        self.assertEqual([s.after for s in a], ["", "", ""])
        self.assertEqual([s.after for s in b], ["11", "1", "11"])
        self.assertEqual([s.pulse for s in a], [False, True, True])
        self.assertFalse(any(s.pulse for s in b))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_controls(self):
        # The closed control starts from two singletons differing only at site 7.
        a = replay("001", 3, initial="0", closed=True)[1]
        b = replay("001", 3, initial="1", closed=True)[1]
        self.assertEqual([s.after for s in a], ["", "", ""])
        self.assertEqual([s.after for s in b], ["11", "1", "11"])
        self.assertEqual([s.pulse for s in b], [False, True, False])
        # The original open FIFO emits on 11, the Bell emits from 0 onward.
        c = replay("001", 3)[1]
        d = replay("01", 4, bell=True)[1]
        self.assertEqual([s.pulse for s in c], [True, False, False])
        self.assertEqual([s.pulse for s in d], [False, False, True, True])


if __name__ == "__main__":
    unittest.main()
