from itertools import product
import unittest

from research.track.cable import track_cable as cable


class CableTests(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            cable.Receiver(())
        with self.assertRaises(ValueError):
            cable.replay("1", ("0",), 20, width=1)
        with self.assertRaises(ValueError):
            cable.replay("", ("1",), 10)

    def test_singletons(self):
        for word, rules, t in (("1", ("",), 12), ("0", ("1",), 14),
                               ("1", ("0",), 126)):
            before = cable.replay(word, rules, t-1, "python", width=2, literal=True)
            self.assertIsNone(before.stop)
            self.assertIsNotNone(before.launch)
            v = cable.replay(word, rules, t+100, "python", literal=True)
            self.assertEqual(v.stop, t)
        self.assertEqual(v.mirrors, [(43, 17)])

    def test_eighth_packet(self):
        receiver = cable.Receiver(("",))
        plain = cable.Packet(True, False)
        receiver.tick(plain)
        receiver.tick(plain)
        receiver.tick(None)
        for i in range(1, 33):
            signal = cable.Packet(i % 3 == 0, i % 7 == 0)
            receiver.tick(signal)
            self.assertEqual(receiver.next.get(1, {}).get("packet"),
                             signal if i % 8 == 0 else None)
            receiver.tick(None)

    def test_literal(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = cable.replay(word, rules, 410, "python", width=3)
                b = cable.replay(word, rules, 410, "python", literal=True)
                self.assertEqual(a, b)
                self.assertEqual(a.heads[0][2], int(word[0]))

    @unittest.skipUnless(cable.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = cable.replay(word, ("0", "10"), 66000)
            b = cable.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.heads[2], (5070, 2, 1))
                self.assertEqual(a.mirrors, [(334, 130), (24527, 8195)])
                self.assertEqual(a.launch, (65489, 5))
                self.assertEqual(a.stop, 65494)
            else:
                self.assertEqual(a.heads[2], (39628, 2, 0))
                self.assertEqual(a.mirrors, [(331, 129), (3020, 1026)])
                self.assertIsNone(a.launch)
                self.assertIsNone(a.stop)


if __name__ == "__main__":
    unittest.main()
