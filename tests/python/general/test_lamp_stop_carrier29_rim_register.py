from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_register as r
from research.general.orbits.orbits import EXE


class Accumulator(TestCase):
    def test_code(self):
        self.assertEqual([r.value(w) for w in r.CODE], list(range(8)))
        for phase in (0, 1):
            for seed in range(8):
                a = r.board("0010", phase, seed)
                b = r.board("1111", phase, seed)
                self.assertEqual(a.start, -r.counter.port(4)-9717-8)
                self.assertEqual((a.start, a.data[:9726]), (b.start, b.data[:9726]))
                self.assertEqual((a.left, b.left, a.right), ("0", "0", b.right))
        for args in (("01", 2, 0), ("01", 0, 8), ("01", 0, -1), ("02", 0, 0)):
            with self.assertRaises(ValueError):
                r.board(*args)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_update(self):
        # Cover all incoming register values and both bits of the terminal marker.
        for k in (0, 1, 2, 3):
            for seed in range(8):
                with self.subTest(k=k, seed=seed):
                    out = r.observe("1"*k, 0, seed, edit=True)
                    lag, digit = divmod((k+1)//2, 2)
                    self.assertEqual(out.arrival, 6+488*k+6980+116*lag)
                    self.assertEqual(out.digit, digit)
                    self.assertEqual(out.register, tuple((seed+j)%8 for j in range(lag+1)))
                    last = out.register[-1]
                    mask = 4 if (k%2 or digit) and not last & 2 else 0
                    self.assertEqual(out.updated, last ^ mask)
                    for w in out.writes:
                        self.assertEqual(w.source, w.action)
                        self.assertEqual(w.edited_action, w.action ^ 1)
                    for lo, hi in ((8, 12), (12, 15), (15, 17)):
                        self.assertTrue(any(lo <= w.age < hi for w in out.writes))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_wrap(self):
        result = r.observe("110"*22, 1, 5)
        self.assertEqual(result.register, tuple((5+j)%8 for j in range(12)))
        self.assertEqual(result.updated, 4)
        self.assertTrue(all(w.edited_action is None for w in result.writes))


if __name__ == "__main__":
    main()
