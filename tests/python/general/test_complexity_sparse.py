from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import sparse, three
from research.general.complexity.sweep import Branch
from research.general.orbits.orbits import EXE


class SparseTest(TestCase):
    def test_all_local_inputs(self):
        sparse.local()
        n = sparse.N
        self.assertEqual(len(set(sparse.POSITIONS)), 2*n-1)
        self.assertEqual(sparse.POSITIONS[0], 0)
        for i in range(2*n-1):
            count, flag = sparse.response(i)
            self.assertEqual(flag, int(not i))
            self.assertEqual(count-sparse.SHIFT, sparse.POSITIONS[max(0, i-1)])

    def test_charges(self):
        n = sparse.N
        # The zero edge can go to any target on each of its two branches.
        for i, a, b in product(range(n), repeat=3):
            script = sparse.actions(i, Branch(7, a, b))
            self.assertEqual(len(script), 2*sparse.CAP+1)
            self.assertEqual([inst.key for inst in script if inst.key is not None], [7])
            for start, bit in product((0, 1, 2*n-2), (0, 1)):
                pos = n-1-i+(b if bit else a) if not start else start-1
                y, mark = sparse.response(start)
                for inst in script:
                    y, mark = inst.update(y, mark, 0 if inst.key is None else bit)
                self.assertEqual((y, mark), (sparse.POSITIONS[pos], 0))

    @skipUnless(three.PRELOAD.is_file() and EXE.is_file(), "build preload_fast and orbit_fast")
    def test_all_raw_sensors(self):
        # All possible count inputs, including the largest one. Each payload
        # must arrive intact and each control is decoded from ordinary cells.
        for i, p in enumerate(sparse.POSITIONS):
            t = sparse.trigger
            a = three.Segments()
            a.append(t.HEAD[0], 16, "")
            t.append_fields(a, "0000"*p, 2*p)
            sparse.append_trigger(a)
            payload = "1101101000011010"
            a.append(int(payload[::-1], 2), len(payload), "")
            data = a.build()
            tick = 24*p+sparse.TRIGGER_TICKS
            ray = 16+56*p+sparse.TRIGGER_WIDTH
            self.assertEqual(len(data), ray+len(payload))
            row = t.Row(data, 1-len(data))
            windows = [(tick, tick-ray-len(payload)+1, len(payload))]
            windows += [(tick+j, tick+j-ray+1, 2) for j in range(12*(sparse.CAP+1))]
            _, cells = t.sample(row, windows)
            self.assertEqual(cells[0][::-1], payload)
            word = "".join("2" if x == "1" else y for x, y in cells[1:])
            count, flag = sparse.response(i)
            self.assertTrue(word.startswith(t.prime.Q*count+t.REGISTER[flag]), (i, count, flag))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            sparse.response(19)
        with self.assertRaises(ValueError):
            sparse.actions(0, Branch(0, 0, 10))
        with self.assertRaises(ValueError):
            sparse.seed(sparse.DEMO, (0, 1))
