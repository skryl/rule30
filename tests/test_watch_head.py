import unittest

from research.watch_head.overview.watch_head import (FRONT, LOW, Cell, channel, check_cycle, check_terminal, cyclic_rail,
                        hidden, layout, replay_channel, replay_hidden, route, terminal)


class Head(unittest.TestCase):
    def test_fixed(self):
        for heads in ((hidden("~"),), (channel(11, 0), channel(77, 1))):
            p = cyclic_rail(heads, 1600)
            self.assertEqual(p, route(heads, p))
            self.assertEqual(p[:500], cyclic_rail(heads, 500))

    def test_inverter(self):
        ordinary = replay_hidden("~", 4)
        changed = replay_hidden("~", 4, change=2)
        for j, (a, b) in enumerate(zip(ordinary, changed)):
            site = -328*j
            tick = 920*j
            self.assertEqual(a.stored, Cell(tick, site+51, j % 2))
            self.assertEqual(a.active, Cell(tick+34, site+35, j % 2))
            self.assertEqual(a.loaded, Cell(tick+214, site-27, (j+1) % 2))
            self.assertEqual(a.written, Cell(tick+274, site-51, j % 2))
            self.assertEqual(a.next.bit ^ b.next.bit, int(j >= 2))

    def test_train(self):
        a = replay_hidden("10=~", initial=1, extra=0xBAD)
        self.assertEqual([j.next.bit for j in a], [1, 0, 0, 1])

    def test_channel(self):
        r = replay_channel([(0, 0), (7, 0)], 2)
        self.assertEqual(r[1].pulse, Cell(568, -262, 1))
        self.assertEqual(r[1].gate, Cell(584, -246, 0))
        self.assertEqual(r[1].next, Cell(1150, -475, 0))
        self.assertEqual(r[3].next, Cell(2300, -951, 0))
        for j in range(len(r)-1):
            self.assertEqual(r[j].next, r[j+1].before)

    def test_nor(self):
        for a in (0, 1):
            for b in (0, 1):
                x = replay_channel([(151, a)], initial=b, extra=0xA3F)[0]
                self.assertEqual(x.argument, Cell(0, 0, a))
                self.assertEqual(x.before, Cell(0, 1, b))
                self.assertEqual(x.pulse, Cell(0, -607, 1))
                self.assertEqual(x.gate, Cell(304, -303, 1-(a | b)))
                self.assertEqual(x.next, Cell(870, -532, x.gate.bit))

    def test_independent_cycles(self):
        command = "~0="
        heads = tuple(map(hidden, command))
        visits = replay_hidden(command, 2, initial=1)
        self.assertEqual(check_cycle(heads, LOW | 1 << 50, visits)[1], 30)
        commands = [(0, 0), (7, 0)]
        heads = tuple(channel(*cmd) for cmd in commands)
        visits = replay_channel(commands, 3, extra=0x123)
        self.assertEqual(check_cycle(heads, 0x123 << 1, visits)[1], 42)

    def test_hidden_terminal(self):
        trace = replay_hidden("~", initial=1, ops="")
        self.assertEqual((trace.first, trace.stable), (None, 31964))
        heads = (hidden("~"), terminal(FRONT))
        self.assertEqual(layout(heads).deadline, 31904)
        self.assertEqual(trace.accumulator, (Cell(31904, 2, 0),))
        self.assertEqual(check_terminal(heads, LOW | 1 << 50, "", trace)[1], 31972)

    def test_channel_terminal(self):
        trace = replay_channel([(1, 1)], ops="1?")
        self.assertEqual((trace.first, trace.stable), (23941, None))
        heads = (channel(1, 1), terminal(()))
        self.assertEqual(trace.accumulator, (Cell(23840, 2, 0), Cell(23940, 2, 1)))
        self.assertEqual(check_terminal(heads, 0, "1?", trace)[1], 23951)

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay_hidden("~", change=0, initial=1)
        with self.assertRaises(ValueError):
            hidden("X")
        with self.assertRaises(ValueError):
            replay_channel([])
        with self.assertRaises(ValueError):
            channel(-1, 0)
        with self.assertRaises(ValueError):
            replay_hidden("=", 3, ops="")
        with self.assertRaises(ValueError):
            cyclic_rail((), 8)
