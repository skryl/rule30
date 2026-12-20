from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return import replay as raw_replay
from research.bobbin.logic_return.bobbin_logic_return_index import (
    EXAMPLE, assemble, compile_page, location, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan


def material(pool, pieces, index=None):
    raw, node = assemble(pool, pieces, index)
    return raw.bits(node)


class IndexTests(TestCase):
    def test_single_slot(self):
        pool, pieces = compile_page([State(1, ())])
        self.assertEqual(location(pool, pieces, 0), 2)
        self.assertEqual(replay(pool, pieces, 0).state, State(1, ()))

    def test_literal(self):
        # This special pair makes the base-case decoder arms empty.
        menu = [State(1, ()), State(3, ())]
        pool, pieces = compile_page(menu)
        quiet = material(pool, pieces)
        self.assertEqual(raw_replay(quiet, 2), (2*len(quiet), quiet))
        for i, dest in enumerate(menu):
            word = material(pool, pieces, i)
            self.assertEqual(len(word), len(quiet))
            self.assertEqual([len(word)-j for j, x in enumerate(word) if x != quiet[j]],
                             [location(pool, pieces, i)])
            self.assertEqual(word[-location(pool, pieces, i)], '1')
            t, v = raw_replay(word, 17)
            self.assertEqual(scan(t, v), dest)
            self.assertEqual(t, replay(pool, pieces, i).commands)

    def test_all_programs(self):
        pool, pieces = compile_page(EXAMPLE)
        offsets = [location(pool, pieces, i) for i in range(len(EXAMPLE))]
        self.assertEqual(offsets, sorted(set(offsets), reverse=True))
        for i, dest in enumerate(EXAMPLE):
            report = replay(pool, pieces, i)
            self.assertEqual(report.state, dest)
            self.assertEqual(report.sweeps, 37)
            self.assertEqual(report.width, 319460255703774350)
        other, parts = compile_page(EXAMPLE[::-1])
        self.assertEqual(offsets, [location(other, parts, i) for i in range(len(parts))])

    def test_generated(self):
        pool, pieces = compile_page(EXAMPLE[:3])
        for i, dest in enumerate(EXAMPLE[:3]):
            for m in range(3):
                report = replay(pool, pieces, i, m)
                self.assertEqual(report.sweeps, 22 + 2*m)
                self.assertEqual(report.state, dest)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            compile_page([])
        with self.assertRaises(ValueError):
            compile_page([State(1, (5,))])
        pool, pieces = compile_page(EXAMPLE[:1])
        with self.assertRaises(ValueError):
            assemble(pool, pieces, 1)
        with self.assertRaises(ValueError):
            assemble(pool, pieces, 0, -1)
