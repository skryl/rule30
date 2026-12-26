"""Independent checks of the two live paths and the delayed binary field."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import PULSES
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    HISTORIES, LEFT, QUIET, RELEASE, RIGHT, TABLE, Store,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def run(path, word):
    out, labels = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, out)), ''.join(map(str, labels))


class ScheduleTest(unittest.TestCase):
    def test_links(self):
        self.assertEqual(len(LEFT)+len(RIGHT), 77)
        for p, h in zip(PULSES, HISTORIES):
            self.assertEqual(run(p, LEFT), (h, ''))
            self.assertEqual(run(h, RIGHT), (p, ''))
            path = p+QUIET
            for v in ('', '000', '20220', '00202'*7):
                self.assertEqual(run(path, LEFT+v+RIGHT), (path, v))

    def test_read_or_keep(self):
        machine = Store()
        for v in ('', '20413', '44022030143123423'):
            node = machine.pack(machine.text(v))
            word = ''.join(str(machine.pool.digit(node, i)) for i in range(machine.pool.length[node]))
            self.assertLessEqual(len(word), 5*len(v)+4)
            for h in HISTORIES:
                self.assertEqual(run(h+RELEASE, word), (h+RELEASE, v))
            for choices in product(HISTORIES, repeat=3):
                path = ''.join(h+QUIET for h in choices)
                self.assertEqual(run(path, word), (path, word))

    def test_literal_size(self):
        m = Store()
        for n, expected in [(8, 62594306900), (3, 62594306725)]:
            raw, node = m.setup((TABLE, TABLE), n, '01001')
            self.assertEqual(raw.length[node], expected)


if __name__ == '__main__':
    unittest.main()
