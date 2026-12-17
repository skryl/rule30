import itertools
import unittest

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import detect, highs
from research.double_relay_bobbin_track.latch_edge_sparse.double_relay_bobbin_track_latch_edge_sparse import Listener, arms


def losses(n, spacing, start=0):
    """All erasure patterns on n highs with spacing retained between losses."""
    yield ()
    for i in range(start, n):
        for rest in losses(n, spacing, i+spacing+1):
            yield (i,)+rest


class SparseTests(unittest.TestCase):
    def test_steps(self):
        for lit, age, arm, bit in itertools.product((False, True), range(8), range(6),
                                                     (False, True)):
            r = Listener(literal=lit)
            r.age, r.arm = age, arm
            self.assertEqual(r.index, 8*arm+age)
            match = bit and age == (3 if lit else 5)
            updated = 5 if arm == 5 or match and arm else 4 if match else max(0, arm-int(bit))
            elapsed = 1 if bit else 7 if age == 7 else (age+1) % 7
            self.assertEqual(r.step(bit), updated == 5)
            self.assertEqual(r.index, 8*updated+elapsed)
            r.wait(10**100+1234)
            self.assertEqual(r.arm, updated)
            self.assertEqual(r.age, 7 if elapsed == 7 else (elapsed+10**100+1234) % 7)

    def test_exact_ticks(self):
        for lit in (False, True):
            for bits in itertools.product((False, True), repeat=11):
                dates = [i for i, b in enumerate(bits) if b]
                hits = list(detect(dates, literal=lit))
                r = Listener(literal=lit)
                result = []
                for b in bits:
                    r.step(b)
                    if b:
                        result.append(r.arm)
                self.assertEqual(list(arms(dates, literal=lit)), result)
                self.assertEqual(r.alarm, any(b-a <= 4 for a, b in zip(hits, hits[1:])))

    def test_every_allowed_pattern(self):
        for lit in (False, True):
            for w in ("0", "00000000001"):
                stream = list(highs("001", w, 1350, literal=lit, delay=2**217+1234))
                for start in range(8):
                    first = stream[start:start+25]
                    for lost in losses(len(first), 8 if w == "0" else 5):
                        received = (t for i, t in enumerate(first) if i not in lost)
                        result = list(arms(received, literal=lit))
                        self.assertEqual(result[-1] == 5, w == "0")

    def test_sixth_pair(self):
        for lit in (False, True):
            seed = list(highs("001", "0", 514, literal=lit))
            self.assertEqual(len(seed), 24)
            # Losing the first pulse of pair 2 and the last pulse of pair 4
            # defers latching until receipt of the final pulse of pair 6.
            received = [t for i, t in enumerate(seed) if i not in (6, 15)]
            self.assertEqual(list(arms(received, literal=lit))[-2:], [1, 5])

    def test_tighter_spacing_fails(self):
        for lit in (False, True):
            live = highs("001", "00000000001", 200, literal=lit)
            received = [t for i, t in enumerate(live) if i not in (1, 6)]
            self.assertEqual(list(arms(received, literal=lit))[5], 5)
            seed = highs("001", "0", 3000, literal=lit)
            received = [t for i, t in enumerate(seed) if i % 8 != 2]
            self.assertTrue(all(value != 5 for value in arms(received, literal=lit)))
            # The seven surviving phases repeat forever.
            phase = [t % 7 for t in received]
            self.assertEqual(phase[:-7], phase[7:])

    def test_bad_input(self):
        for dates in ([-1], [5, 5], [5, 4]):
            with self.assertRaises(ValueError):
                list(arms(dates))


if __name__ == "__main__":
    unittest.main()
