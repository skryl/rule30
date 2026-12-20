from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_weight as weight


class PrimeWeightTest(TestCase):
    def test_transfers(self):
        for op, (_, delay, width) in weight.TABLE.items():
            self.assertEqual(len(weight.block(op)), width)
            for state in range(5):
                final = weight.finger.UPDATE[int(op)][state] if op in ("0", "1") else state
                extra = int(op == f"+{state}") - int(op == f"-{state}")
                self.assertEqual(prime.route(weight.word(op), state), (final, delay+extra))

    def test_raw_bit(self):
        left = ("?", "+2", "0", "-4", "?")
        right = ("?", "+2", "1", "-4", "?")
        x, y = weight.install(left), weight.install(right)
        self.assertEqual(x.start, y.start)
        self.assertEqual([i for i, (a, b) in enumerate(zip(x.data[::-1], y.data[::-1])) if a != b],
                         [36+8912+12940+weight.finger.PIN])
        self.assertEqual(list(weight.locations(left)), list(weight.locations(right)))

    def test_observe_both(self):
        for word in ("? +2 ? 0 -4 ?", "0 1 +0 ? -2 ? -0 ?", "0 0 +3 +3 ? -3 ? -3 ?"):
            program = word.split()
            _, _, expect = weight.execute(program)
            _, cells = weight.replay(program)
            self.assertEqual(list(cells), expect)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            weight.execute(["-2"])
        with self.assertRaises(ValueError):
            weight.install(["+7"])
