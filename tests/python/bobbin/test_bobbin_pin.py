"""The projected cone, binary queue, tap and real receiver use the same dates."""

import unittest

from research.bobbin.pin.bobbin_pin import (
    BASE, BIRTH, DUE, HEADER, LOW, OPEN, PAIR, PIN, PROBE, RANK, RATE, TRIGGER,
    Queue, actuator, initial, launch, point, stage, step, walk,
)


class Pin(unittest.TestCase):
    def test_literal_coordinates(self):
        self.assertEqual(BASE, -10583613)
        self.assertEqual((BIRTH, TRIGGER, DUE), (131328, 131330, 33844133))
        self.assertEqual(point(OPEN, PIN + 1), 10714932)
        self.assertEqual(point(OPEN, PIN + 2), 10714933)
        self.assertEqual(point(BIRTH, PIN), 10714932)
        self.assertEqual(point(TRIGGER, LOW), 10714930)
        for a, b in PAIR:
            x = initial(a, b)
            self.assertEqual(x >> 13, HEADER)
            self.assertEqual(walk(HEADER, RATE), HEADER)
            self.assertEqual(walk(x, OPEN), stage(a, b))
            self.assertEqual(stage(a, b) ^ stage(1 - a, b), 1 << 5)
            self.assertEqual(stage(a, b) ^ stage(a, 1 - b), 1 << 6)
            self.assertEqual(walk(x >> 4, RATE << RANK), (x >> 4) ^ 1)

    def test_direct_alarm_input(self):
        for a, b in PAIR:
            y = walk(initial(a, b), OPEN)
            self.assertEqual(y & 31, 24)
            z = step(y)
            self.assertEqual(z & 15, 6)
            self.assertEqual(bool(z & PROBE), bool(a & b))
            self.assertEqual(actuator(z), a & b)
            self.assertEqual(actuator(z ^ PROBE), 1 - (a & b))
            for tail in range(64):
                self.assertEqual(actuator((z & 31) | (tail << 5)), a & b)

    def test_real_birth_then_head(self):
        for b in (0, 1):
            t, q = launch(1, b, 1)
            self.assertEqual(t, BIRTH)
            self.assertEqual(q, Queue(1, f"{b}010000"))
            t2, q2 = launch(1, b, 3)
            self.assertEqual(t2, (135936, 4722432)[b])
            self.assertEqual(q2.bits[0], "1")
            self.assertEqual(q2.phase, 3)
            z = walk(initial(1, b), t)
            self.assertEqual(bool(z & PROBE), bool(b))
            x, y = z, z ^ PROBE
            for _ in range(t2 - t):
                x, y = step(x), step(y)
            self.assertEqual((x ^ y) >> 4, 1)
            self.assertEqual(bool(x & PROBE), not b)
            self.assertLess(t2, DUE)

    def test_source_and_intervention(self):
        stop = {(0, 0): (3, 5376), (0, 1): (14, 20965632), (1, 0): (9, 649984)}
        for (a, b), (n, date) in stop.items():
            self.assertTrue(launch(a, b, n - 1)[1].bits)
            self.assertEqual(launch(a, b, n), (date, Queue(n % 5, "")))
            self.assertLess(date, DUE)
        q = Queue(0, "110").step()
        self.assertEqual(q.bits, "1010000")
        altered = Queue(1, q.bits[:2] + "0" + q.bits[3:])
        self.assertTrue(altered.after(17).bits)
        self.assertFalse(altered.after(18).bits)
        self.assertEqual(q.after(13), Queue(4, "10000"))
        self.assertGreater(len(q.after(19999).bits), 250)


if __name__ == "__main__":
    unittest.main()
