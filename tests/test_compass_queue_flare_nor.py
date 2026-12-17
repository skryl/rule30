"""A fresh contact, the ordinary Queue and its one-cell diagnostic."""

from itertools import product
from unittest import TestCase

from research.compass_queue.flare_nor.compass_queue_flare_nor import (
    HEADER, LO, LOW, PROGRAM, delay, destination, encode, read_prefix,
    replay, supported, tape, upper,
)
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestQueueFlareNor(TestCase):
    def test_raw_header(self):
        self.assertEqual(HEADER, 26)
        for n in range(7):
            for v in product("01", repeat=n):
                word = "".join(v)
                y = upper(word)
                self.assertEqual(y, upper(word[:2]))
                self.assertEqual(evolve(y, 1) >> 10, HEADER)
                self.assertEqual(evolve(y, 2) >> 9, y >> 9)
                self.assertEqual(evolve(y, 32) ^ y, 1)
                self.assertEqual((y << 18) | LOW, int(destination(0, word)[::-1], 2))

    def test_all_direct_panels(self):
        for n in range(5):
            for v in product("01", repeat=n):
                word = "".join(v)
                count = 9 if word.startswith("11") else 128
                _, data = sample(encode(word), [(11*i+10, 9, 10) for i in range(count)])
                want = [971]*2+[715]*6+[203] if count == 9 else [971]*count
                self.assertEqual([int(z[::-1], 2) for z in data], want)

    def test_fresh_exterior(self):
        for low, high in product("01", repeat=2):
            for tail in ("", "00001110", "1"*48, "010101011"*20):
                # At contact the ordinary wall has advanced ten ticks.
                y = Row("11010011"+low+high+tail, 9, LEFT[-(39*10 % 143):]+LEFT[:-(39*10 % 143)])
                _, data = sample(y, [(u, -2, 4) for u in range(41)])
                hit = next((i for i, bits in enumerate(data) if bits == "0011"), None)
                self.assertEqual(hit, 30 if low+high == "00" else None)

    def test_short(self):
        for word in ("", "0", "1", "10", "11", "110", "11101010"):
            r = replay(word)
            want = word.startswith("11")
            self.assertEqual(r.first_alarm, 128 if want else None)
            self.assertEqual(r.first_mark_step, 1 if want else None)

    def test_miss(self):
        self.assertFalse(supported("01"))
        r = replay("01")
        self.assertEqual((r.first_mark_step, r.first_alarm), (1, None))

    def test_inputs(self):
        for m in (0, 1, 4, 8):
            t = 4*(m+2)
            for b in (0, 1):
                w = tape(m, b)
                r = replay(w)
                self.assertEqual((delay(w), r.prefix, r.four_writes), (t, t, m+1))
                self.assertEqual(r.first_mark_step, t+1 if b else None)
                self.assertEqual((r.promotion, r.tap), (t+2, 29+104*t))
                self.assertEqual(r.before_change, 1-b)
                self.assertEqual(r.first_alarm, 128+209*t if b else None)
                if b:
                    self.assertEqual(r.contacts, ("11",)*2+("01",)*6+("00",))
                else:
                    self.assertEqual(r.contacts, ("11",)*12)
                    s = list(PROGRAM.states(w, t+68))
                    self.assertEqual(s[t:t+65], s[t+4:])

    def test_decoder(self):
        for m in (0, 2, 5):
            d = 4*(m+2)
            w = 2*(41+104*d+144)+1-LO
            for b in (0, 1):
                _, rows = sample(encode(tape(m, b)), [(i, LO, w) for i in range(d+1)])
                for u, bits in enumerate(rows):
                    self.assertEqual(read_prefix(bits), (m, b, u))
                    with self.assertRaises(ValueError):
                        read_prefix(bits[:2*(41+103*d+u+144)-LO])

    def test_exchange(self):
        for w0, w1 in [("10", "11"), ("10", "11001"), (tape(0, 0), tape(0, 1)),
                       (tape(3, 0), tape(3, 1))]:
            t = delay(w0)
            a = 29+104*t
            windows = [(t+2, LO, 64+a-LO)]
            x, y = [sample(encode(v), windows)[1][0] for v in (w0, w1)]
            self.assertEqual([LO+i for i, (b, c) in enumerate(zip(x, y)) if b != c], [a])
            self.assertEqual(replay(w0, True).first_alarm, 128+209*t)
            self.assertIsNone(replay(w1, True).first_alarm)

    def test_exclusions(self):
        for word in ("00", "010", "100", "100011111", "x"):
            with self.assertRaises(ValueError):
                replay(word)
        for word in ("", "0", "1", "01"):
            with self.assertRaises(ValueError):
                replay(word, True)
