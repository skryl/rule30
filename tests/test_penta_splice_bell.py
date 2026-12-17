from itertools import product
from unittest import TestCase

from research.penta.splice.penta_splice import west
from research.penta.splice_bell.penta_splice_bell import install, layout, replay, table, western


class SpliceBellTests(TestCase):
    def test_empty_and_terminal(self):
        tape = western([])
        self.assertEqual(table([]), ["", "01"])
        for d in range(2):
            self.assertEqual(replay([], tape, d), ([d], [], layout(0)[-1] if d else None))

    def test_same_source(self):
        program = [(1, 0), (0, 0), (0, 1)]
        tape = western(program)
        self.assertTrue(tape.endswith(west(program)))
        a, b = (install(tape, d) for d in range(2))
        self.assertEqual(a.start, 13)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a.data[-1], b.data[-1])
        self.assertEqual(len(a.data)+12, layout(len(program))[0]+7)

    def test_all_toggles(self):
        for p, b in product(range(2), repeat=2):
            program = [(p, b)]
            tape = western(program)
            for d, edit in product(range(2), repeat=2):
                e = (d | b) ^ (1-p) ^ edit
                actual = replay(program, tape, d, [0]*edit, east="100110"*16)
                self.assertEqual(actual, ([d, e], [(d | b) ^ edit], layout(1)[-1] if e else None))

    def test_survival(self):
        program = [(1, 0), (0, 1), (0, 0), (1, 0)]
        tape = western(program)
        for changes in ([], [0], [0, 1], [0, 1, 2], [2, 2]):
            _, _, tick = replay(program, tape, 0, changes)
            expected = (1 ^ (sum(i >= 1 for i in changes) % 2))
            self.assertEqual(tick, layout(len(program))[-1] if expected else None)
