"""Compare moving observations with direct ordinary Rule 30 updates."""

import unittest
from research.general.trace_shift import trace_shift as ts


def rows(initial, last):
    x = set(initial)
    for t in range(last+1):
        yield x
        x = {i for i in range(min(x)-1, max(x)+2)
             if (i-1 in x) ^ (i in x or i+1 in x)}


class SignalTest(unittest.TestCase):
    def test_contacts(self):
        for seed in (1, 3, 0x6b, 0x45571):
            start = {j for j in range(seed.bit_length()) if seed >> j & 1}
            orbit = tuple(rows(start, 72))
            contacts = set()
            for k in range(32):
                received = ts.edge(k, 40, seed)
                for n, (a, b) in enumerate(received):
                    t = k+n
                    j = t-2*k-1
                    self.assertEqual((a, b), (j in orbit[t], bool({j, j+1} & orbit[t])))
                self.assertEqual(received[0], (0, 1))
                contacts.add(received)
            self.assertEqual(len(contacts), 32)

    def test_taps(self):
        self.assertEqual(tuple(ts.find_tap(i, 400) for i in range(4)), ts.TAPS)
        with self.assertRaises(ValueError):
            ts.find_tap(3, 399)

    def test_scalar(self):
        for k in (1, 5, 15):
            for high in (False, True):
                orbit = tuple(rows(({0} if high else set()) | {2*k}, k+18))
                for e in ts.replay(k, ts.TAPS[:3], initial=high):
                    a = e.site
                    row = orbit[e.tick]
                    self.assertEqual((e.old, e.control, e.data, e.new),
                                     (a-1 in row, a in row, a+1 in row, a in orbit[e.tick+1]))

    def test_assignments(self):
        for n, start in enumerate((2, 14, 112, 3192), 1):
            inputs, outputs = set(), set()
            prev = None
            for k in range(start, start+2**n):
                w = ts.replay(k, ts.TAPS[:n])
                a, b = ts.code(w, "data"), ts.code(w, "new")
                inputs.add(a)
                outputs.add(b)
                if prev is not None:
                    self.assertEqual(prev, a)
                prev = b
                self.assertEqual(a, ts.code(w, "change"))
                self.assertEqual(ts.code(w, "control"), "0"*n)
            self.assertEqual(len(inputs), 2**n)
            self.assertEqual(inputs, outputs)

    def test_one_control(self):
        for k in range(3192, 3208):
            w = ts.replay(k)
            for altered in (ts.replay(k, initial=True), ts.replay(k, restore=True)):
                for before, after in zip(w, altered):
                    self.assertTrue(before.change or after.change)
                    if before.site == before.tick:
                        self.assertEqual(before.data, after.data)
                        self.assertEqual(after.change, 1)
                    else:
                        self.assertNotEqual(before.data, after.data)
        self.assertEqual(ts.code(ts.replay(3199), "change"), "0000")
        self.assertEqual(ts.code(ts.replay(3199, initial=True), "change"), "1111")
        self.assertEqual(ts.code(ts.replay(3199, restore=True), "change"), "1111")

    def test_incoming_edit(self):
        for k in (3192, 3199, 3207):
            w = ts.replay(k)
            for i in range(len(w)):
                z = ts.replay(k, flip=i)
                self.assertEqual(w[:i], z[:i])
                self.assertEqual(w[i].old, z[i].old)
                self.assertNotEqual(w[i].data, z[i].data)
                self.assertNotEqual(w[i].new, z[i].new)

    def test_guardrails(self):
        with self.assertRaises(ValueError):
            ts.edge(1, 20, 2)
        with self.assertRaises(ValueError):
            ts.replay(0)
        with self.assertRaises(ValueError):
            ts.replay(12, (2, 3))
        with self.assertRaises(ValueError):
            ts.replay(30, initial=True, restore=True)


if __name__ == "__main__":
    unittest.main()
