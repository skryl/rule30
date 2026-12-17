from itertools import product
from unittest import TestCase

from research.compass_growth.counter_stop.compass_growth_counter_stop import Board
from research.double.live.double_live import detector
from research.double.live_cycle.double_live_cycle import State, delay, step
from research.double.live_cycle.double_live_cycle_relay import install, moving, observe, replay, signal
from research.general.orbits.orbits import sample


class LiveRelayTest(TestCase):
    def test_positive_single_one(self):
        # Length and residue of Two.LiveCycle.Relay.encoder.data.
        for i, j, size, residue in (
            (0, 0, 1036, 6602779824293839945),
            (1, 2, 2834, 10163455032585648175),
            (2, 2, 3611, 2789375281037591002),
        ):
            row = install(i, j)
            self.assertEqual((len(row.data), int(row.data, 2) % 18446744073709551557),
                             (size, residue))
            self.assertEqual(row.data[1-row.start:], "0"*(-Board(i, j).ray)+"1")

    def test_delayed_launch_and_repeated_visits(self):
        for i, j in product(range(4), repeat=2):
            n, d = i+j, Board(i, j)
            t = delay(i, j)
            a = observe(install(i, j), n, t+6*d.p, "python")
            expected = State("drain", i, j)
            due = 0
            for v in a.visits:
                self.assertEqual((v.state, v.tick), (expected, due))
                expected, due = step(expected), v.tick+v.delay
            if not n%2:
                self.assertEqual((a.enable, a.launch, a.hit), (None, None, t))
                self.assertEqual(a.visits[-1].state.pc, "stop")
                continue
            self.assertEqual((a.enable, a.hit), (t, None))
            self.assertEqual(a.launch, t+(d.start+d.p-t)%(2*d.p))
            out = [v.tick for v in a.visits if v.window == "moving"
                   and v.state == State("drain", n, 0)]
            self.assertEqual(out, list(range(a.launch, t+6*d.p+1, 2*d.p)))
            self.assertGreaterEqual(len(out), 3)

    def test_direction_write_changes_the_next_valid_leg(self):
        for i, j in ((1, 0), (1, 2), (2, 1), (2, 3)):
            d, n = Board(i, j), i+j
            row = install(i, j)
            a = replay(i, j, 1, "python")
            for offset in (0, d.p):
                t = a.launch+offset+2*n
                first, last = a.launch+offset+d.p, a.launch+offset+5*d.p
                windows = [(u, p, w) for u in range(t+1, last+2)
                           for p, w in ((u+1, 1-d.ray), (-64, 67))]
                plain, edited = [sample(row, windows, "python", flip=f)[1]
                                 for f in (None, (t+1, t+2))]
                for k in range(2, len(plain), 2):
                    self.assertNotEqual(plain[k][0], edited[k][0])
                    self.assertEqual(plain[k][1:], edited[k][1:])
                    self.assertNotEqual(edited[k+1], detector(False))
                due = first
                expected = (State("drain", n, 0) if not offset else State("back0", 0, n))
                while due <= last:
                    k = 2*(due-t-1)
                    v = moving(d, due, edited[k], edited[k+2])
                    self.assertEqual(v.state, expected)
                    expected, due = step(expected), due+v.delay

    def test_waiting_is_observed(self):
        i, j = 1, 2
        row = install(i, j)
        d = Board(i, j)
        a = observe(row, i+j, 448, "python")
        self.assertEqual((a.enable, a.launch, a.hit), (443, None, None))
        _, raw = sample(row, [(t, t+1, 1-d.ray) for t in range(443, 450)], "python")
        self.assertEqual(raw.index(signal(d)), 6)
        self.assertEqual(observe(row, i+j, 449).launch, 449)
        with self.assertRaises(ValueError):
            observe(row, i+j, -1)
