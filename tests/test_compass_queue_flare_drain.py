import unittest
from itertools import product

from research.compass_queue.flare_drain.compass_queue_flare_drain import Geometry, IDLE, PROGRAM, family, install, replay, tape


class Drain(unittest.TestCase):
    def test_domain(self):
        self.assertEqual({s for w in product("01", repeat=7) if family(s := "".join(w))},
                         {"0010011", "0011010", "0011011"})
        self.assertEqual([tape(0, k) for k in (0, 1, None)],
                         ["0010011", "0011010", "0011011"])
        self.assertFalse(family("0010010"))
        with self.assertRaises(ValueError):
            replay("0010010")
        with self.assertRaises(ValueError):
            tape(0, 2)
        with self.assertRaises(ValueError):
            replay("0010011", edit=4)
        with self.assertRaises(ValueError):
            replay("0011011", edit=8, through=200)

    def test_draining_source(self):
        for d in range(6):
            m = 3*d+1
            for i in range(m+1):
                w = tape(d, i)
                k = m+2+i
                j = 3*k+1
                states = list(PROGRAM.states(w, 5*len(w)))
                self.assertEqual(states[j], (1, "1"+"101"*m))
                self.assertEqual(states[j+3*m+1], (2, "001"*m+"0"))
                self.assertEqual(states[j+6*m+1], (2, "0"*(m+1)))
                self.assertEqual(len(states)-1, j+7*m+2)
                self.assertEqual(states[-1][1], "")
            live = list(PROGRAM.states(tape(d), 12*(m+1)))
            self.assertEqual(live[-1], live[-4])
            self.assertTrue(live[-1][1])

    def test_raw_input(self):
        for d in (0, 1, 3):
            g = Geometry(d)
            live = install(tape(d))
            for i in range(3*d+2):
                hit = install(tape(d, i))
                self.assertEqual((hit.start, hit.left, hit.right, len(hit.data)),
                                 (live.start, live.left, live.right, len(live.data)))
                self.assertEqual([j for j, (b, c) in
                                  enumerate(zip(hit.data, live.data), hit.start) if b != c],
                                 [g.cell(i)])
        self.assertEqual((Geometry(0).pin, Geometry(0).cell(0), Geometry(0).cell(1)),
                         (868, 1738, 2024))

    def test_matched_width(self):
        for compact in (False, True):
            for d in (0, 1):
                m = 3*d+1
                g = Geometry(d, compact)
                live = replay(tape(d), compact=compact)
                self.assertIsNone(live.first_lost)
                self.assertIsNone(live.first_empty)
                self.assertEqual(live.column, (IDLE*(len(live.column)//11+1))[:len(live.column)])
                for i in range(m+1):
                    k = m+2+i
                    hit = replay(tape(d, i), compact=compact)
                    stop = 3*k+1+7*m+2
                    self.assertEqual((hit.first_empty, hit.first_lost), (stop, g.stamp(stop)))
                    self.assertEqual(hit.trials[-1].written_index, 3*(i+1))
                    self.assertEqual(hit.trials[-1].pin, 0)
                    self.assertEqual(live.trials[k].pin, 1)
                    self.assertEqual(live.trials[k].queue, "011"*(m+1))
                    self.assertEqual(hit.column[:hit.first_lost], live.column[:hit.first_lost])

    def test_opposite_edits(self):
        for compact in (False, True):
            g = Geometry(0, compact)
            live = replay(tape(0), compact=compact)
            for i in (0, 1):
                k = 3+i
                hit = replay(tape(0, i), compact=compact)
                blocked = replay(tape(0, i), compact=compact, edit=k)
                forced = replay(tape(0), compact=compact, edit=k)
                self.assertEqual(blocked.column, live.column)
                self.assertEqual(forced.first_lost, hit.first_lost)
                end = hit.first_lost+1
                self.assertEqual(forced.column[:end], hit.column[:end])
            late = replay(tape(0), compact=compact, edit=53)
            self.assertEqual(late.first_lost, g.trial(53)+15+2*g.shift)
            self.assertEqual(late.trials[-1].written_index, 153)
            self.assertEqual(late.trials[-1].pin, 1)

    def test_python_backend(self):
        hit = replay("0010011", compact=True, backend="python")
        self.assertEqual(hit.first_lost, 1755)
        self.assertIsNone(replay("0010011", compact=True, through=1754).first_lost)


if __name__ == "__main__":
    unittest.main()
