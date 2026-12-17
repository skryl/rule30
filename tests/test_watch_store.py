import unittest

from research.watch.store import watch_store as store


class Accumulator(unittest.TestCase):
    def test_inverse_columns(self):
        import random
        rnd = random.Random(30)
        for size, ticks in ((0, 5), (12, 0), (80, 1), (42, 100), (23, 4096), (32, 4131)):
            row = (store.WALL * (1 + size//155))[:size]
            controls = bytes(rnd.randrange(2) for _ in range(ticks))
            expected = row
            for pulse in reversed(controls):
                a, b = pulse, 0
                old = bytearray(size)
                for i, y in enumerate(expected):
                    old[i] = a
                    a, b = y ^ (a | b), a
                expected = bytes(old)
            self.assertEqual(store._back(row, controls), expected)
            self.assertEqual(store._back(store._back(row, controls[11:]), controls[:11]), expected)

    def test_instruction(self):
        for w in (0x52, 0x35, store.INITIAL | (0xCAFE << 48)):
            for token in "01?-":
                r = store.replay(token, w)
                q = store.apply(token, w & 1)
                expected = 1 if q is None else 101 if q else None
                self.assertEqual(r.first, expected)
                if expected is None:
                    self.assertIsNotNone(r.stable)
                if q is not None:
                    updated = r.visits[1][2]
                    self.assertEqual(updated.bit_length(), w.bit_length() + 100)
                    self.assertEqual(store.undo(updated, 1), (token, w))

    def test_chain(self):
        for code, first in (("111?01", None), ("11?01", 201), ("1?0?", 301),
                            ("01-1", 401), ("1-?10-1?1", 701)):
            r = store.replay(code)
            self.assertEqual(r.first, first)
            _, _, w = r.visits[-1]
            used = len(r.visits) - 1
            self.assertEqual(store.undo(w, used), (code[:used], store.INITIAL))

    def test_recall(self):
        archives = {}
        for g in range(16):
            for i in range(4):
                a, b = i & 1, i >> 1
                r = store.replay(f"{a}{b}", gate=g)
                answer = g >> i & 1
                self.assertEqual(r.first is not None, bool(answer))
                self.assertEqual(r.stable is not None, not answer)
                _, _, w = r.visits[-1]
                self.assertEqual(w.bit_length(), 315)
                self.assertEqual(w & ((1 << 35) - 1), 0x555555552)
                self.assertEqual(w, archives.setdefault(i, w))
                for gate, address in enumerate(store.ADDRESSES):
                    self.assertEqual(w >> (address - 2) & 1, gate >> i & 1)
                alt = store.replay(f"{a}{b}", gate=g, flip=True)
                self.assertEqual(alt.first is not None, not answer)
                self.assertEqual(alt.stable is not None, bool(answer))
                self.assertEqual(alt.visits[-1][2] ^ w, 1 << (store.ADDRESSES[g] - 2))
        self.assertEqual(store.replay("11", gate=8).first, 626)

    def test_invalid(self):
        for code in ("2", "AB"):
            with self.assertRaises(ValueError):
                store.replay(code)


if __name__ == "__main__":
    unittest.main()
