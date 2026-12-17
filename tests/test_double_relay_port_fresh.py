"""Generated FIFO digits, retained through older reads on a shared station."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port.double_relay_port import PERIOD, WRITE
from research.double_relay.port_fresh.double_relay_port_fresh import (LABELS, _reference, crossings, cycle, install, pins,
                                     point, pulses, replay, rotate, source, start)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Local(unittest.TestCase):
    def test_four_rounds(self):
        for d in words(4):
            for m in words(len(d)):
                if len(m) != len(d):
                    continue
                self.assertEqual(len(source(m).rules), len(d)+14)
                self.assertEqual(len(cycle(d)), 4*len(d)+16)
                for pair in LABELS[1:]:
                    state = LABELS.index(pair)
                    observed = [state]
                    for op in cycle(d)+cycle(m)*3:
                        state = op[state]
                        observed.append(state)
                    self.assertEqual(LABELS[state], pair)
                    self.assertEqual(observed, list(_reference(d, m, pair, len(observed))))

    def test_fifo(self):
        d, m = "01011", "11001"
        for z in LABELS[1:]:
            w = [x for _, x in source(m).states(start(d, z), len(m)+14)]
            self.assertEqual(w[4], d+"1"+z)
            self.assertEqual(w[len(m)+5], z+"1")
            self.assertEqual(w[-1], start(m, rotate(z)))

    def test_bounds(self):
        for d, which, n in (("", "A", 1), ("0", "B", 2), ("1", "C", 1)):
            with self.assertRaises(ValueError):
                point(d, which, n)
        with self.assertRaises(ValueError):
            replay("0", "1", 20, "00", flip="A")
        with self.assertRaises(ValueError):
            install("0", "", 3)
        self.assertEqual(point("1", "B", 1, 2), 169)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_independent(self):
        x = replay("1", "0", 20)
        self.assertEqual(pulses(x), (112740, 125872))
        self.assertEqual(crossings(x, 1), ((1, 1, 1),))
        for which, after, t, seen, out in (
            ("A", 0, 13795, (106174, 119306), (0, 1)),
            ("B", 0, 33493, (99608,), (1, 0)),
            ("A", 1, 53191, (106174, 119306), (0, 1)),
            ("B", 1, 59757, (99608,), (1, 0))
        ):
            n = point("1", which, after)
            self.assertEqual(n*PERIOD+WRITE, t)
            y = replay("1", "0", 20, flip=which, after=after)
            self.assertEqual(x.written[:n+1], y.written[:n+1])
            self.assertEqual(x.events[:n], y.events[:n])
            self.assertEqual(pins(y.written[n]), (1, 1))
            self.assertEqual((x.pin[n], y.pin[n]), (1, 0))
            self.assertEqual(crossings(y, 1), ((*out, 1),))
            self.assertEqual((pins(y.written[11])[0], pins(y.written[12])[0]), out)
            self.assertEqual(pulses(y), seen)

    def test_all_triples(self):
        values, rows = set(), []
        for z in LABELS[1:]:
            obs = replay("01", "10", 14, z)
            values.update(crossings(obs, 2))
            a, b = (pins(obs.written[i])[0] for i in (2, 5))
            self.assertEqual((a, b), tuple(map(int, z)))
            rows.append(install("01", "10", 14, z).row)
        self.assertEqual(len(values), 8)
        for row in rows:
            self.assertEqual(row.data[:-82], rows[0].data[:-82])
            self.assertEqual((row.start, row.left, row.right), (rows[0].start, "0", "0"))

    def test_regenerated(self):
        trace = replay("", "", 22)
        self.assertEqual([pins(trace.written[i])[0] for i in (2, 5, 18, 21)], [1, 1, 1, 0])


if __name__ == "__main__":
    unittest.main()
