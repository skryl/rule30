from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_adjust as adjustment
from research.general.orbits.orbits import EXE


class RimAdjustment(TestCase):
    def test_command(self):
        a, b = (adjustment.field(d)[::-1] for d in range(2))
        self.assertEqual(len(a), 7789)
        self.assertEqual(a[:5005], b[:5005])
        self.assertEqual(a[5333:], b[5333:])
        self.assertNotEqual(a, b)
        with self.assertRaises(ValueError):
            adjustment.field(2)

    def test_alignment(self):
        for t in range(4000):
            m = adjustment.distance(t)
            self.assertTrue(3*((t+141)//85) < m <= 3*((t+141)//85)+140)
            self.assertEqual((t+5569+293*m) % 140, 70)

    def test_stationary_code(self):
        for k in range(20):
            for d in (0, 1):
                for b in (0, 1):
                    base = adjustment.predict("0"*2801, d)[1].time
                    word = "1"*(140*k)+"0"*(140*(20-k))+str(b)
                    _, event = adjustment.predict(word, d)
                    self.assertEqual(event, (base+16994*k+281*d*b, 12*d*b, b))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_adjustment(self):
        for word in ("0", "1", "110", "1011", "1"*17):
            for d in (0, 1):
                k = word.count("1")
                got = adjustment.observe(word, d)
                self.assertEqual(got.count, k+d*(k % 2))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_generated_input(self):
        for k in (0, 1, 6, 9):
            w = "0"+"1"*k
            x = adjustment.observe(w, 1).count
            y = adjustment.observe(w, 1, index=0).count
            self.assertEqual(y-x, 0 if k % 2 else 2)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first_signal(self):
        for d in (0, 1):
            for b in (0, 1):
                got = adjustment.observe(str(b), d, stationary=True)
                self.assertEqual(got.first, (117784+281*d*b, 12*d*b, b))
                self.assertEqual(got.count, b+d*b)


if __name__ == "__main__":
    main()
