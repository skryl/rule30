from itertools import product
import unittest

from research.track.next import track_next as old
from research.track.stack import track_stack as stack


class StackTests(unittest.TestCase):
    def test_seed_chain(self):
        for n in range(1, 5):
            for bits in product("01", repeat=n):
                tape = "".join(bits)
                marker = 2*(stack.body(tape)+1)
                rx = stack.Receiver(("",))
                for t in range(2, marker+n):
                    rx.tick(False if t < marker and t % 2 == 0 else None, False)
                self.assertEqual(len(rx.cells), n)
                self.assertTrue(all(c.mode == "space" for c in rx.cells.values()))

    def test_last_return(self):
        for n in range(5):
            for word in ("0", "1"):
                amount = stack.body(word)
                rx = stack.Receiver(("",))
                rx.active = True
                rx.cells = {i: stack.Cell("space") for i in range(n)}
                rx.next = {0: {"begin": (False, 0, amount, 1)}}
                final = 4*8**n*amount
                notices = []
                for t in range(final+1):
                    for d, port in rx.next.items():
                        if "last" in port:
                            notices.append((d, t))
                    bit = t == final if t and t % 4 == 0 else None
                    events = rx.tick(bit, False)
                    if t < final:
                        self.assertFalse(events)
                    else:
                        self.assertEqual(events, [("done", 0, None), ("head", 0, 1)])
                self.assertEqual(len(rx.cells), n+1)
                self.assertEqual(notices, [(i, final-4*8**(i+1)+i+2)
                                            for i in reversed(range(n))])

    def test_no_fresh_channel(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = stack.replay(tape, rules, 410, "python", width=2)
                b = old.replay(tape, rules, 410, "python", literal=True)
                self.assertEqual(a[:-1], b[:-1])

    def test_writes(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                x = stack.replay("1", (word, ""), 8400, "python")
                self.assertEqual(x.heads[1][2], int(word[0]))
                self.assertEqual(x.completions[0][0], 16*(stack.body(word)+1)+1)

    @unittest.skipUnless(stack.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = stack.replay(word, ("0", "10"), 66000)
            b = stack.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.heads[2], (4994, -54, 1))
                self.assertEqual((a.stop, a.cells), (65598, 6))
            else:
                self.assertEqual(a.heads[2], (39554, -56, 0))
                self.assertEqual((a.stop, a.cells), (None, 7))


if __name__ == "__main__":
    unittest.main()
