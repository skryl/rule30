from unittest import TestCase

from research.forward_loom_bobbin.duet.forward_loom_bobbin_duet import EXAMPLE, Machine
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import encode, step


class TestDuet(TestCase):
    def test_initial_cells(self):
        m = Machine()
        control = m.leaf("301"), m.leaf("24")
        node = m.board(control, 0, 1)
        w = (3, 0, 1)+(1,)*2+(2, 4)+(1,)*10
        raw = encode(w)
        self.assertEqual("".join(m.raw(node, i) for i in range(len(raw))), raw)
        t, tape = step(*step(0, raw))
        self.assertEqual((t, len(tape)), (60*len(w)+31, 10*len(w)+3))
        self.assertEqual(scan(t, tape), State(4, w))
        with self.assertRaises(IndexError):
            m.raw(node, len(raw))

    def test_sweeps(self):
        m = Machine()
        word = "1231434331413234143340212110"
        node = m.join(*(m.leaf(d) for d in word))
        for p in range(5):
            expected = send(p, tuple(map(int, word)))
            y = m.sweep(p, node)
            self.assertEqual(tuple(m.digit(y, i) for i in range(m.length[y])),
                             expected.ones)
            self.assertEqual((p+m.threes[node]) % 5, expected.write)

    def test_both_registers(self):
        m = Machine()
        control = m.build(EXAMPLE, 2)
        for x, y in ((0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (6, 5)):
            r = m.replay(m.board(control, x, y))
            self.assertEqual(r.empty is not None, x > 0 and y > 0)
        r = m.replay(m.board(control, 1, 2))
        self.assertEqual(r.cells, 456208445500822241809581697087682358436)
        self.assertEqual(r.empty, 1155728567579866578922896579474429875724)
        self.assertIsNone(m.replay(m.board(m.build(EXAMPLE, 1), 1, 2)).empty)

    def test_inc_x(self):
        m = Machine()
        program = (("incX", 1), ("decX", 2, 0), ("halt",))
        a = m.build(program, 2)
        for x, y in ((0, 0), (2, 3)):
            self.assertIsNotNone(m.replay(m.board(a, x, y)).empty)
        self.assertIsNone(m.replay(m.board(m.build(program, 1), 0, 0)).empty)

    def test_domain(self):
        m = Machine()
        with self.assertRaises(ValueError):
            m.build(EXAMPLE, -1)
        with self.assertRaises(ValueError):
            m.board((0, 0), 0, -1)
