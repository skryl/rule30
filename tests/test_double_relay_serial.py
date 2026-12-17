import itertools
import unittest

from research.double_relay.frame.double_relay_frame import install, observe, record, replay
from research.double_relay.guard.double_relay_guard import _bits, _digit, _step
from research.double_relay.serial.double_relay_serial import decode, frames, paired, reader, scan
from research.general.orbits.orbits import sample


class SerialTests(unittest.TestCase):
    def test_one_column_and_four_digits(self):
        for d, w, q, u in itertools.product(range(4), (60679, 60695, 9937), range(2), range(2)):
            data = _digit(d, _bits(w, 17), "python")+f"{q}1{u}"
            z = int(data[::-1], 2)
            col = ""
            for t in range(14):
                col += str(z >> (28-t) & 1)
                z = _step(z)
            self.assertEqual(col[1], "0")
            self.assertEqual(col[13], str(int(w != 9937)))
            for i in range(7):
                self.assertIsNone(decode(col[i:i+6]))
            self.assertEqual(decode(col[7:13]), d)

    def test_independent_inputs_and_two_instruction_tables(self):
        from research.double_relay.frame_pair import double_relay_frame_pair as pair
        from research.double_relay.slope import double_relay_slope as slope

        for x, y in itertools.product((0, 1, 2, 3, 6), (0, 1, 2, 3, 5, 9, 28)):
            row = pair.install(x, y).row
            groups = tuple(paired(scan(row)))
            left, right = zip(*groups)
            self.assertEqual(left, tuple(pair.observe(row)))
            self.assertEqual(right, tuple(slope.observe(row)))
            for frameset, module in ((left, pair), (right, slope)):
                self.assertEqual([item for f in frameset for item in f.emit()],
                                 [item for f in module.observe(row) for item in f.emit()])

    def test_full_program_and_repeated_edits(self):
        for y in (*range(16), 24, 31):
            m = install(y)
            baseline = tuple(observe(m.row))
            es = tuple(scan(m.row))
            self.assertEqual(tuple(frames(es)), baseline)
            self.assertEqual(tuple(e.digit for e in es[:-1]),
                             tuple(d for f in baseline for d in record(f.code)))
            self.assertEqual(es[-1], (m.geometry.horizon, m.geometry.pin, y.bit_count() % 2, None, "1"))
            if y in (3, 9, 24):
                t = replay(m)
                u = replay(m, edits=range(len(t.writes)))
                changed = tuple(scan(m.row, flips=[w.edit for w in t.writes]))
                self.assertEqual(tuple(frames(changed)), u.frames)
                self.assertEqual([e.samples for e in changed], [e.samples for e in es])
                self.assertNotEqual([e.gate for e in changed], [e.gate for e in es])

    def test_strict_single_probe(self):
        g, row = install(5)
        req = []
        for k in range(g.capacity+1):
            j = g.site-9*k
            req.append((13*k, j, 1))
            req.extend((13*k+t, j-11, 1) for t in range(1, 13 if k < g.capacity else 2))
        _, data = sample(row, req)
        calls = []

        def probe(t, j):
            self.assertEqual(t, len(calls))
            self.assertEqual((t, j, 1), req[t])
            calls.append(t)
            return int(data[t])

        self.assertEqual(tuple(reader(g.site, probe)), tuple(scan(row)))
        self.assertEqual(len(calls), g.horizon+2)


if __name__ == "__main__":
    unittest.main()
