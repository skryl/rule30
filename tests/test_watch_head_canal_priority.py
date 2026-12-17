from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head_canal.priority.watch_head_canal_priority import INPUTS, PROGRAM, install, replay, request


class Priority(TestCase):
    def test_two_sites(self):
        x = install(1, "000")
        for word in INPUTS:
            y = install(1, word)
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            self.assertEqual(int(x.data[::-1], 2) ^ int(y.data[::-1], 2),
                             int(word[0]) << 59 | int(word[2]) << 48)

    def test_first_candidate(self):
        for word in INPUTS:
            states = list(PROGRAM.states(word, 4))
            i = next((i for i, (phase, tape) in enumerate(states)
                      if phase == 0 and tape.startswith("1")), None)
            self.assertEqual(i, 0 if word[0] == "1" else 2 if word[2] == "1" else None)
            for n in (0, 1, 13):
                _, record = replay(n, word, backend="python")
                self.assertEqual(record.first, None if i is None else 297+143*i+129*n)

    def test_counterfactuals(self):
        for word in INPUTS:
            for v in (0, 1):
                x = replay(0, word, v, "python")[1]
                self.assertEqual(x.edited, int(word[2]) != v)
                self.assertEqual(x.later, (54, 103, v))
                self.assertEqual(x.first, 297 if word[0] == "1" else
                                 583 if word[2] == "1" and v else None)

    def test_ordinary_rejections(self):
        for n in (0, 13):
            for word in INPUTS:
                k = (22 if word[0] == "1" else 44) + 129*(n//13)
                _, data = sample(install(n, word), [(4+13*i, 1, 8) for i in range(k+1)],
                                 "python")
                for i, value in enumerate(data):
                    z = int(value[::-1], 2)
                    self.assertEqual(z % 8, 3)
                    self.assertEqual(request(z), i == k and word != "000")

    @skipUnless(EXE.is_file(), "native replay")
    def test_backends(self):
        for n in (1, 13, 45):
            for word in INPUTS:
                for v in (0, 1):
                    x = replay(n, word, v, "scalar")[1]
                    self.assertEqual(replay(n, word, v)[1], x)

    def test_domain(self):
        for word in ("", "00", "010", "011", "1000"):
            with self.assertRaises(ValueError):
                install(1, word)
        with self.assertRaises(ValueError):
            replay(0, "000", 2)
