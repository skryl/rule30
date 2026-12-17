import unittest

from research.general.fresh_storage import fresh


class Fresh(unittest.TestCase):
    def test_word_and_receiver(self):
        fresh.check(128)

    def test_first_write_reverses_each_target(self):
        ordinary, changed = (list(fresh.replay(20, suppress)) for suppress in (False, True))
        self.assertEqual(len(ordinary), 20)
        for n, ((t, a), (u, b)) in enumerate(zip(ordinary, changed, strict=True)):
            self.assertEqual(t, u)
            for diagnostic, row in enumerate((a, b)):
                target = int(row[113][1])
                self.assertEqual(target, 1 ^ (n & 1) ^ diagnostic)
                self.assertEqual([i for i in range(2) if row[113][i+2] != row[139][i+2]],
                                 [target])
