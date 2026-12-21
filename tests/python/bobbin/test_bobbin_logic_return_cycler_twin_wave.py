from collections import deque
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_duo import block, passage, passes
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_wave import (
    LAYOUT, LEFT, LOADER, LOOP, PATTERN, PULSE, RIGHT, TABLE, UNIT, check, frame, install, record,
)


class TestTwinWave(unittest.TestCase):
    def test_station(self):
        self.assertEqual(block('4212320', LEFT), ('1442113', LEFT))
        self.assertEqual(block('1442113', LOOP), ('1442113', LOOP))
        self.assertEqual(block('1442113', RIGHT), ('2123204', RIGHT))
        self.assertEqual(block('1442113', PULSE*5), ('1442113', ''))
        self.assertEqual(block('1223344', UNIT)[0], '1223344')
        self.assertEqual(block('1223344', PULSE+RIGHT)[0], '0203200')
        self.assertTrue(block('4020320', LEFT)[1].startswith('1'))

    def test_controller(self):
        self.assertTrue(passes(TABLE, LAYOUT, 5, 7))
        self.assertTrue(passage(7, LOADER.adjust(1, 0, 5, 0), LAYOUT[1, 0]))
        self.assertTrue(passage(7, LOADER.adjust(1, 0, 5, 1), None))
        self.assertEqual('2'+LOADER.word(3, 4), frame(3, 4))

    def test_literal(self):
        for n, y in ((0, 0), (1, 2), (3, 1)):
            quiet, t = check(n, y, 3)
            self.assertGreater(quiet, t)
            self.assertGreater(t, 0)
        with self.assertRaises(ValueError):
            check(2, 3, 0)

    def test_each_command(self):
        for m in (10, 11):
            expected = list(record(0, m, 9))
            command = ''.join(w for _, w in expected)
            q = deque(install(0, m))
            rules = '10000', '00100', '01000', '0', '00110'
            for i, b in enumerate(command):
                self.assertEqual(q.popleft(), b)
                if b == '1':
                    q.extend(rules[i % 5])
            self.assertEqual(PATTERN in command, m == 11)
