import itertools
import unittest

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import detect, highs
from research.double_relay_bobbin_track.latch_edge_budget.double_relay_bobbin_track_latch_edge_budget import Listener, scores


class BudgetTests(unittest.TestCase):
    def test_all_states(self):
        for lit in (False, True):
            for k in range(5):
                r = Listener(k, literal=lit)
                for i in range(8*(k+2)):
                    score, age = divmod(i, 8)
                    for bit in (False, True):
                        r.age, r.score = age, score
                        self.assertEqual(r.index, i)
                        hit = bit and age == (3 if lit else 5)
                        count = min(k+1, score+int(hit))
                        self.assertEqual(r.step(bit), count == k+1)
                        updated = 1 if bit else 7 if age == 7 else (age+1) % 7
                        self.assertEqual(r.index, 8*count+updated)
                        r.wait(10**120+39)
                        self.assertEqual(r.age, 7 if updated == 7 else (updated+10**120+39) % 7)

    def test_ticks_and_skips(self):
        for lit in (False, True):
            for bits in itertools.product((False, True), repeat=10):
                times = [i for i, b in enumerate(bits) if b]
                r = Listener(1, literal=lit)
                result = []
                for b in bits:
                    r.step(b)
                    if b:
                        result.append(r.score)
                self.assertEqual(list(scores(times, 1, literal=lit)), result)

    def test_every_erasure_through_three(self):
        for lit in (False, True):
            for w in ("0", "00000000001"):
                stream = tuple(highs("001", w, 650, literal=lit, delay=2**109+123))
                for k in range(4):
                    prefix = stream[:4*(2*k+1)]
                    for n in range(k+1):
                        for lost in itertools.combinations(range(len(prefix)), n):
                            received = [t for i, t in enumerate(prefix) if i not in lost]
                            result = list(scores(received, k, literal=lit))
                            self.assertEqual(result[-1] == k+1, w == "0")
                            if w != "0":
                                self.assertLessEqual(result[-1], n)
                            self.assertEqual(result[-1],
                                             min(k+1, len(list(detect(received, literal=lit)))))

    def test_deadline_and_false_score(self):
        for lit, k in itertools.product((False, True), range(5)):
            seed = highs("001", "0", 176*k+74, literal=lit)
            damaged = [t for j, t in enumerate(seed) if j not in {4*i+2 for i in range(k)}]
            result = list(scores(damaged, k, literal=lit))
            self.assertEqual(result[-2:], [k, k+1])
            live = highs("001", "00000000001", 484*(k+1), literal=lit)
            damaged = (t for j, t in enumerate(live) if j not in {23+15*i for i in range(k)})
            self.assertEqual(list(scores(damaged, k, literal=lit))[-1], k)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            Listener(-1)
        for dates in ([-1], [5, 5], [5, 4]):
            with self.assertRaises(ValueError):
                list(scores(dates, 1))


if __name__ == "__main__":
    unittest.main()
