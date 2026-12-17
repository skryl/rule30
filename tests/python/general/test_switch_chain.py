import unittest
from itertools import product

from research.general.switch_chain.switch_chain import IDLE, PATCH, TILE, Record, advance, check, parse, prepare, replay


class SwitchTests(unittest.TestCase):
    def test_certificates(self):
        check()

    def test_full_alphabet(self):
        data = [Record(f, c, d, e) for f in range(4)
                for c, d, e in product(range(2), repeat=3)]
        for x in (0, 1):
            for r in data:
                first, last = replay([r], 2, x)
                self.assertEqual(first.result, r.result(x))
                self.assertEqual(first.result, last.x)
                self.assertEqual(first.result, last.result)
                if r.f == 2:
                    self.assertEqual(first.result, r.e ^ (x if r.d else r.c))
                if r.f == 1:
                    self.assertEqual(first.second, r.d ^ (x & (1-r.c)))
                if first.a or first.b or first.z:
                    second, end = replay([r], 2, x, post=(0, 1-first.second))
                    self.assertEqual(second.result, 1-first.result)
                    self.assertEqual(end.x, second.result)

    def test_independent_read(self):
        for e, a, b, z in product(range(2), repeat=4):
            r = Record(3, 1, 0, e)
            events = list(replay([r], 5, replace=(0, a, b, z)))
            self.assertEqual(events[-1].x, e ^ (a if b else z))
            self.assertEqual(events[0].second, a ^ (b | z))

    def test_all_later_controls(self):
        data = [parse(w) for w in ("3000", "3110", "3001", "3111")]*4
        n = 32
        ordinary = list(replay(data, n))
        for k in (0, 5, 17):
            edited = list(replay(data, n, post=(k, 1-ordinary[k].second)))
            self.assertEqual(edited[:k], ordinary[:k])
            for start, changed in zip(ordinary[k+1:], edited[k+1:]):
                self.assertEqual((start.d, start.c), (changed.d, changed.c))
                self.assertEqual(start.b, 1-changed.b)
                self.assertEqual(start.second, 1-changed.second)
                self.assertEqual(start.result, 1-changed.result)

    def test_exact_one_site(self):
        for k in range(6):
            old, origin = prepare([], 12, 1)
            new, _ = prepare([IDLE]*k+[parse("1011")], 12, 1)
            ray = -24*k-18
            for tick in (16*k+11, 16*k+12):
                self.assertEqual(advance(old, tick) ^ advance(new, tick), 1 << (origin+ray))

    def test_masked_or_selected(self):
        for x in range(2):
            for d in range(2):
                data = [Record(1, 0, d, 1)] + [parse("3000"), parse("3110")]
                stages = list(replay(data, 8, x))
                self.assertEqual(stages[0].b, x)
                self.assertEqual(stages[1].x, x ^ (x & d))

    def test_exact_background(self):
        word = (TILE << 76) | TILE
        mask = (1 << 76)-1
        self.assertEqual(advance(word, 1) & mask, (word >> 49) & mask)
        seed, origin = prepare([], 16, 0)
        self.assertEqual(seed >> (origin-155), PATCH)
        data = [parse(w) for w in ("2100", "1110", "3001")]
        a, j = prepare(data, 60)
        for i in range(-j, -80-392*len(data)+1):
            self.assertEqual((a >> (j+i)) & 1, (TILE >> ((i+155) % 76)) & 1)

    def test_errors(self):
        with self.assertRaises(ValueError):
            parse("101")
        with self.assertRaises(ValueError):
            list(replay([], 1, post=(1, 0)))
        with self.assertRaises(ValueError):
            list(replay([parse("0010")], 1, initial=0, post=(0, 1)))


if __name__ == "__main__":
    unittest.main()
