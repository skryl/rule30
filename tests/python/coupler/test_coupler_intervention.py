import unittest

from research.coupler.wake.coupler_wake import seed
from research.general.orbits.orbits import sample


def edited(word, tick, end, backend):
    requests = [(t, 0, 4) for t in range(end+1)]
    _, samples = sample(seed(word), requests, backend, flip=(tick, 3))
    first = next((t for t, w in enumerate(samples) if w[:2] == "01"), None)
    # The native runner records the pre-intervention value at tick itself.
    return samples[tick], first


class TestIntervention(unittest.TestCase):
    def test_first_contact(self):
        for backend in ("auto", "python"):
            self.assertEqual(edited(0x1316, 37, 150, backend), ("1010", 39))
            self.assertEqual(edited(0xF316, 37, 150, backend), ("1100", None))

    def test_release_on_different_cycles(self):
        for word in (0x1216, 0xF216):
            for cycle in (0, 1, 2, 3, 12, 20):
                t = 11+13*cycle
                self.assertEqual(edited(word, t, t+2, "auto"), ("1101", t+2))
