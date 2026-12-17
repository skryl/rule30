from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial, step
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_learn.two_six_valve_learn import Port, Reader
from research.two_six.valve_nor.two_six_valve_nor import XOR, circuit, compile_row, gate, key, logical, outputs, record


class SixValveNorTest(TestCase):
    def test_all_phases(self):
        start = Reply(1, 96)
        reader = Reader(start)
        for _ in range(5):
            reader.discover()
        seen = set()
        for a in range(32):
            port = Port(after(start, a), reader.sites, 5, a)
            seen.add(tuple(port.row.read(i) for i in port.taps))
            b, times = gate(port, 3, 1, 2)
            x, y = logical(port, 1), logical(port, 2)
            self.assertEqual(sum(times[-3:]), 8*(4 if x or y else 6))
            self.assertLessEqual(7*8, sum(times))
            self.assertLessEqual(sum(times), 12*8)
            self.assertEqual(b.row, after(start, b.now))
            for i in port.taps[:3]:
                self.assertEqual(b.row.read(i), port.row.read(i))
            self.assertEqual(logical(b, 3), 0)
            self.assertEqual(logical(b, 4), int(not (x or y)))
        self.assertEqual(len(seen), 32)

    def test_compose(self):
        row = Reply(1, 96)
        for t, expected in enumerate((46832, 46041, 50178, 55475, 55476, 48709, 53510, 49807)):
            ports = list(circuit(row, t))
            self.assertEqual(ports[-1].now, expected)
            self.assertEqual(ports[-1].row, after(row, expected))
            for old, new, (a, b) in zip(ports, ports[1:], XOR):
                self.assertEqual(logical(new, old.width+1),
                                 int(not (logical(old, a) or logical(old, b))))
                for j in old.taps:
                    self.assertEqual(new.row.read(j), old.row.read(j))
            self.assertEqual(logical(ports[-1], 12), logical(ports[0], 1) ^ logical(ports[0], 2))
        with self.assertRaises(LimitError):
            list(circuit(row, 0, max_rays=12))

    def test_uniform_schema(self):
        table = (("incX", 1), ("decY", 2, 4), ("incY", 3), ("decX", 4, 0), ("halt",))
        for pc in range(5):
            for x in range(4):
                for y in range(4):
                    s = State(pc, x, y)
                    q = initial(table, s)
                    word = key(table, s)
                    m = len(table)-1
                    d = x+y+1
                    self.assertEqual(word.index(1), m+1)
                    self.assertEqual(word.index(1, m+2), m+2+d)
                    vec = word[m+3+d:]
                    self.assertEqual(vec[(m+1)*(4+2*m)+m], 0)
                    self.assertEqual(vec, record(table, q, blank=True))
                    for _ in range(6):
                        q = step(table, q)
                        vec = outputs(m, vec)
                        self.assertEqual(vec, record(table, q))

    def test_stationary_input(self):
        for table in ((("halt",),), (("incX", 0),), (("decX", 0, 1), ("halt",))):
            state = State(0, 1, 0)
            row = compile_row(table, state)
            for t, v in enumerate(key(table, state)):
                self.assertEqual(after(row, t).read(17+t), v)
