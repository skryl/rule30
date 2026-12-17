"""All 52 backward cases, both polarities and ordinary Queue replays."""
from unittest import TestCase

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT, inverse
from research.compass_queue.flare_switch.compass_queue_flare_switch import (
    HEADER, PROFILE, PROFILES, PROGRAM, destination, encode, layout,
    read_prefix, replay, tape,
)
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestQueueFlareSwitch(TestCase):
    def test_inverse_table(self):
        self.assertEqual(len(PROFILE), 13)
        for p, word, drift in PROFILES:
            self.assertNotEqual(word & 1, int(bit(p)))
            for high in range(4):
                x = {16: high & 1, 17: high >> 1}
                for i in range(15, -33, -1):
                    y = int(bit(p+i+1)) if i < -1 else (word >> (i+1)) & 1
                    x[i] = y ^ (x[i+1] | x[i+2])
                a = next(i for i in range(-32, 1) if x[i] != int(bit(p+i-39)))
                value = sum(x[a+j] << j for j in range(17))
                q, correction = PROFILE[value]
                self.assertNotIn(value, (721, 9937))
                self.assertEqual((p+a-39) % 143, q)
                self.assertEqual(-3*a, 26+drift-correction)
                self.assertLess(a, 0)

    def test_socket(self):
        for want, key in enumerate((0x2D1, 0x26D1)):
            for datum in range(2):
                for continuation in ("", "10100", "1"*16):
                    x = Row(f"{key:017b}"[::-1]+str(datum)+continuation, 0,
                            "".join(bit(36-i) for i in range(143)))
                    bits = list(x.cone(-3, 14, 3))[-1]
                    self.assertEqual(bits[:10], tuple(int(bit(18+i)) for i in range(-10, 0)))
                    self.assertEqual(sum(b << i for i, b in enumerate(bits[10:])),
                                     48+128*(datum ^ want))

    def test_header(self):
        self.assertEqual(HEADER, 27)
        self.assertNotEqual(evolve(HEADER, 1), HEADER)
        self.assertEqual(evolve(HEADER, 2), HEADER)

    def test_earlier_samples(self):
        for word in ("", "0", "1", tape(0, 0), tape(2, 1)):
            t, wait, _, _ = layout(word)
            bits = destination(word)
            for _ in range(t+wait):
                bits = inverse(bits)
            self.assertEqual(encode(word), Row(bits+"0", 9, LEFT))

    def test_decoder(self):
        for b in (0, 1):
            word = tape(2, b)
            t, _, _, a = layout(word)
            _, data = sample(encode(word), [(u, 9-143, a+163) for u in range(t+1)])
            for u, bits in enumerate(data):
                self.assertEqual(read_prefix(bits), (2, b, u))

    def test_short(self):
        for word in ("", "0", "1"):
            x, y = replay(word), replay(word, True)
            self.assertEqual((x.opening, x.tap), (98, 913))
            self.assertEqual(x.first_alarm, 1921 if word == "1" else None)
            self.assertEqual(y.first_alarm, None if word == "1" else 1921)
            self.assertEqual(x.first_mark_step, 1 if word == "1" else None)

    def test_unbounded_pair(self):
        for m in (0, 1, 4, 8):
            t = 3*(m+1)
            for b in (0, 1):
                x = replay(tape(m, b))
                self.assertEqual((x.pair_writes, x.first_mark_step), (m+1, t+1 if b else None))
                self.assertEqual((x.opening, x.tap), (t+6, 211+104*t))
                self.assertEqual(x.before_change, 1-b)
                self.assertEqual(x.first_alarm, 425+209*t if b else None)

    def test_one_bit(self):
        for m in (0, 3):
            t = 3*(m+1)
            for b in (0, 1):
                x = replay(tape(m, b), True)
                self.assertEqual(x.socket, 48+128*b)
                self.assertEqual(x.first_alarm, None if b else 425+209*t)

    def test_outside(self):
        self.assertEqual(encode("0101"), encode("0011"))
        self.assertEqual(list(PROGRAM.states("0101", 1))[-1], (1, "101"))
        for w in ("0101", "00", "101", "1000", "x"):
            with self.assertRaises(ValueError):
                replay(w)
