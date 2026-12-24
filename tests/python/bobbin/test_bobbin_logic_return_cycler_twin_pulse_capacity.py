"""Independent checks of the fourth-sweep budget at the tag source."""

from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_reload import gate, literal
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan import RULES, replay


def descendants(word, path):
    """A packet inside a row, with external entrance phases at its left."""
    for q in path:
        bits = "".join(RULES[d] for d in word)
        word = tuple((q + i) % 5 for i, bit in enumerate(bits) if bit == "1")
    return word


def fourth(word, k):
    """Ordinary unsteered queue from a Reload frame."""
    bits = literal(word + "3" * (4 * k), (1 + k) % 5)
    return list(replay(bits, 4))[-1].labels.count("3")


class CapacityTest(unittest.TestCase):
    def test_all_entrance_phases(self):
        maxima = []
        for d in range(5):
            counts = [descendants((d,), p).count(3) for p in product(range(5), repeat=4)]
            maxima.append(max(counts))
        self.assertEqual(maxima, [2, 2, 2, 0, 2])

    def test_prices(self):
        for x, y in product(range(3), repeat=2):
            for body in ("", "01234", "4433310204"):
                word = gate((x, y), body)
                for k in (0, 3, 5, 8, 13, 25):
                    a, b = (6, 10) if k % 5 == 0 else (10, 11)
                    self.assertEqual(fourth(word, k), 5 * len(body) + a*x + b*y)

    def test_arbitrary_frames(self):
        for d in range(5):
            for body in ("", "01234", "4344440", "433311" * 7):
                self.assertLessEqual(fourth(body, 100+d), 2 * len(body))


if __name__ == "__main__":
    unittest.main()
