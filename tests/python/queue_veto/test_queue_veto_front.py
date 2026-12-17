"""Fast deterministic samples. The long rank-33 replay is opt-in."""
from itertools import product
from unittest import TestCase

from research.queue_veto.front.queue_veto_front import flight, install, source, survey, train
from research.queue_veto.parity.queue_veto_parity import walk


class Frontier(TestCase):
    def test_placement(self):
        self.assertEqual(install(""), install("0"))
        self.assertEqual(install("0"), ("000000011001", 16, 13059, 445683, 969981))
        self.assertEqual(install("1"), ("000000110001", 16, 12675, 446067, 970365))
        for f in (install, train, source):
            with self.assertRaises(ValueError):
                f("02")

    def test_generations(self):
        for length in range(1, 7):
            for letters in product("01", repeat=length):
                label = "".join(letters)
                odd = label.count("1") % 2
                cells, m, entry, stage, date = install(label)
                self.assertEqual(len(cells), 14*length-2)
                self.assertEqual(m, 16*length)
                self.assertEqual(entry+stage+9*length+1, 7 << m)
                self.assertEqual(entry+date, 15 << m)
                self.assertEqual(entry+source(label), (13 if odd else 7) << m)
                self.assertEqual(train(label) & 7, 1 if odd else 4)
        self.assertGreater(source("1011"*18), 2**1000)

    def test_flight(self):
        for label, word in zip(("00", "01", "10", "11"),
                               (10880871100, 10877697161, 16019547721, 16010716244)):
            self.assertEqual(train(label), word)
            for t in (0, 1, 18, 400):
                self.assertEqual(flight(word, t), walk(word << (2*t), t) % (1 << 360))

    def test_short(self):
        rows = survey()
        self.assertEqual(rows["0"][:-1], (-22, 5683767560260, 2070546579431, 226388,
                                          445693, 330, 331))
        self.assertEqual(rows["1"][:-1], (-28, 82947334454, 49609683495, 142473,
                                          839293, None, None))
        other = survey(backend="python")
        for key, row in rows.items():
            self.assertEqual(row[:-1], other[key][:-1])
