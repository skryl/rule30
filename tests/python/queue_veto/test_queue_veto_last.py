from itertools import product
import unittest

from research.queue_veto.last.queue_veto_last import expand, inspect_source, replay, seed
from research.general.rule30.rule30 import Program, words


class LastTests(unittest.TestCase):
    def test_table_and_literal_seed(self):
        program = Program(("0", ""))
        self.assertEqual(expand(program).rules,
                         ("", "", "0001", "", "", "", "", ""))
        row, period = seed(program, "1")
        self.assertEqual((row.start, row.data, period), (-5, "101010001", 16))

    def test_exhaustive_sources(self):
        for rules in product(words(2), repeat=2):
            for word in words(3):
                inspect_source(Program(rules), word, 5)

    def test_empty_and_skip(self):
        for word, tick in (("", 18), ("0", 288)):
            r = replay(Program(("",)), word, len(word))
            self.assertEqual(r.hit_tick, tick)
            self.assertLess(r.hit_tick, r.empty_tick)

    def test_generated_bit(self):
        program = Program(("0", ""))
        r = replay(program, "1", 2)
        self.assertEqual(r[1:], (10, 8, 36864, 40960))
        self.assertEqual(replay(program, "1", 2, "packed")[1:], r[1:])

    def test_renewal(self):
        r = replay(Program(("1",)), "1", 1)
        self.assertEqual(r[1:], (6, None, None, None))
