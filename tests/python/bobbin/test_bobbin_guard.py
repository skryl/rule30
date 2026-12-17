import unittest

from research.bobbin.board.bobbin_board import load, schedule
from research.bobbin.guard.bobbin_guard import EPOCH, RATE, SEED, canal, decode, echoes, terminal_run, window
from research.bobbin.lace_mark.bobbin_lace_mark import advance, body, date
from research.general.rule30.rule30 import words


class BobbinGuardTests(unittest.TestCase):
    def test_every_phase(self):
        host = window(14)
        self.assertEqual(host.tape, advance(0, SEED, host.command))
        self.assertGreater(host.end, 32*host.begin)
        ticks = set()
        for tape in words(8):
            for phase in range(5):
                t = host.insert(tape, phase)
                self.assertLess(host.begin, t)
                self.assertLess(t, host.end)
                self.assertLessEqual(t, 32*host.begin)
                k, v = decode(t)
                self.assertEqual((k % 5, v), (phase, tape))
                self.assertNotIn(t, ticks)
                ticks.add(t)

    def test_three_writes(self):
        for n in (0, 1, 3, 9, 20, 50):
            host, run = terminal_run(n)
            self.assertEqual(host.tape, advance(0, SEED, host.command))
            self.assertEqual(len(run), 5*n+18)
            self.assertEqual([r % 5 for _, r, v in run if v.startswith("1")], [3]*3)
            self.assertEqual(run[-4][2], "000")
            self.assertFalse(run[-1][2])
            for t, k, tape in run:
                self.assertEqual(date(k, tape), t)
                self.assertLess(host.begin, t)
                self.assertLess(t, host.end)

    def test_count_and_empty_patterns(self):
        for tape in words(9):
            j = 3
            current = date(j, tape)//RATE
            blank = date(j, "")//RATE
            for extra in range(len(tape)+4):
                period = 1 << (j+extra+1)
                count = echoes(tape, extra)
                threshold = len(tape)+1+("0" not in tape)
                self.assertEqual(count, current//period)
                self.assertEqual(count == 0, extra >= threshold)
                matches = not extra or not tape or tape.startswith("1"+"0"*(extra-1))
                self.assertEqual((current-blank) % period == 0, matches)

    def test_positive_copies(self):
        for bits in ("", "1", "011", "001000"):
            seed = load(bits, bits)
            j = schedule(len(bits)).index
            tape = advance(0, seed, j)
            n = date(j, tape)//RATE
            count = echoes(tape, 1)
            self.assertGreaterEqual(count, 1 << (len(tape)-1))
            self.assertTrue(tape.startswith("1"))
            self.assertEqual(count, (body(tape)+2)//2)
            self.assertGreater(n-(count << (j+2)), date(0, seed)//RATE)
            self.assertEqual(echoes(tape, len(tape)+1), 0)

    def test_canal(self):
        for t in range(13):
            row = canal(t)
            self.assertNotIn("0"*7, row+row)
            self.assertIn("0"*6, row+row)
            self.assertEqual(canal(t+1), row[41:]+row[:41])

    def test_physical_moving_half(self):
        # Bit k is moving coordinate -k. Truncation on the western side
        # cannot influence these coordinates under the one-sided update.
        mask = (1 << 96)-1
        for seed in (1, 0x6DB1, 0x1CDE5):
            rows = [seed]
            for _ in range(4096):
                x = rows[-1]
                rows.append((x ^ ((x << 1) | (x << 2))) & mask)
            for j in range(10):
                changed = rows[1 << j] ^ rows[0]
                self.assertTrue(changed)
                east = 2*(changed & -changed)-1
                for n in range(2048):
                    self.assertEqual((rows[n] ^ rows[0]) & east == 0,
                                     n % (2 << j) == 0)
                    self.assertEqual((rows[n] ^ rows[n+(2 << j)]) & east, 0)

    def test_invalid(self):
        for t in (EPOCH*RATE-1, EPOCH*RATE+1, RATE << EPOCH.bit_length()):
            with self.assertRaises(ValueError):
                decode(t)
        with self.assertRaises(ValueError):
            window(0).insert("1", 5)
        with self.assertRaises(ValueError):
            terminal_run(-1)
        with self.assertRaises(ValueError):
            echoes("x", 0)
