import unittest
from research.watch_head_canal.prime_wire.watch_head_canal_prime_wire import FLAG, IDLE, PRIME, WORDS, replay, verify_choices


class PrimeWireTest(unittest.TestCase):
    def test_choices(self):
        assert verify_choices() == (19, 4, 9)


    def test_all_assignments(self):
        for n in (0, 1, 2, 13):
            for w in WORDS:
                a, low, high = replay(n, w), replay(n, w, 0), replay(n, w, 1)
                assert a.pin == int(w != FLAG)
                assert a == (high if a.pin else low)
                assert high.first_break is None and high.lock is not None
                assert low.lock is None
                assert low.first_break == 1169 + 129*n - (13 if not n and a.panel in (21, 29) else 0)
                assert (a.first_break is not None) == (w == FLAG)
                if n > 0:
                    assert a.panel == (PRIME if w == FLAG else IDLE)


if __name__ == "__main__":
    unittest.main()
