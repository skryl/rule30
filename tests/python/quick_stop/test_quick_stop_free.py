import unittest
from collections import Counter

from research.quick_stop.free.quick_stop_free import (ARMED, FAST, LATE, SEED, SLOW, choose, encode, install,
                             operands, raw, replay, validate, verify)


class FreeClock(unittest.TestCase):
    def test_certificates(self):
        validate()
        self.assertEqual(FAST & SLOW, 0)
        self.assertEqual(Counter(map(choose, range(128))), {0: 78, 2: 36, 3: 14})

    def test_common_west(self):
        x = install()
        y = install(SEED)
        self.assertEqual((x.left, x.start), (y.left, y.start))
        self.assertEqual((len(x.left), x.start, x.right), (143, -4, "0"))
        self.assertTrue(all(x[i] == y[i] for i in range(-300, 21)))
        self.assertEqual(sum(x[i+1] << i for i in range(35)), LATE)

    def test_perturbations(self):
        zero = encode("")
        for word in ("0", "10001", "0011000", "1"*90):
            x = encode(word)
            changes = [i for i in range(-100, 150) if x[i] != zero[i]]
            self.assertEqual(changes, [21+j for j, b in enumerate(word) if b == "1"])
        self.assertEqual(list(operands(raw(encode("0"*32), 80)[1])), [42, 79]*40)
        self.assertEqual(verify(*raw(encode("01"), 8)).stop, 43)

    def test_late(self):
        r = replay()
        self.assertEqual((r.launch, r.operand, r.delay, r.stop), (123, 125, 2, 1385))
        self.assertEqual(r.distinct_misses, 17)
        self.assertEqual(r.reports, (1384, 1385, 1388))
        self.assertEqual(replay(cycles=512, edit=123).stop, None)
        early = replay(cycles=124)
        self.assertEqual((early.operand, early.stop), (125, None))

    def test_all_operands(self):
        for p in range(128):
            z = ARMED | (p << 20)
            r = replay(z, 10, backend="python")
            if choose(p):
                self.assertEqual(r.launch, 0)
                self.assertEqual(r.stop, 11*choose(p)+10)
            else:
                self.assertNotEqual(r.launch, 0)

    def test_suffix_free(self):
        for p in (3, 8, 14, 28, 40, 77, 125):
            for tail in ("001", "1", "1101"):
                x = install(ARMED | (p << 20) | (1 << 26), tail)
                r = verify(*raw(x, 14))
                if choose(p | 64):
                    self.assertEqual(r.stop, 11*choose(p | 64)+10)
                else:
                    self.assertNotEqual(r.launch, 0)

    def test_ordinary_cone(self):
        x = install(SEED)
        expected = ["".join(map(str, row)) for row in x.cone(0, 27, 131)]
        self.assertEqual(raw(x, 12, "python")[1], expected)
        self.assertEqual(list(operands(expected)), [42, 79]*6)

    def test_edit_any_trial(self):
        for k in range(14):
            r = replay(SEED, k+10, edit=k, backend="python")
            self.assertEqual(r.launch, k)
            self.assertEqual(r.stop, 11*k+(32 if k % 2 else 43))
            self.assertEqual(r.operand, 77 if k % 2 else 40)

    def test_input_validation(self):
        for z in (-1, 0, 17):
            with self.assertRaises(ValueError):
                install(z)
        for p in (-1, 128):
            with self.assertRaises(ValueError):
                choose(p)
        for e in (-1, 4):
            with self.assertRaises(ValueError):
                replay(cycles=4, edit=e)


if __name__ == "__main__":
    unittest.main()
