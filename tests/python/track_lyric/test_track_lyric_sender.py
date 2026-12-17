import unittest
from collections import deque
from random import Random

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, words
from research.track_lyric.overview.track_lyric import background, index
from research.track_lyric.sender.track_lyric_sender import (
    UNIT, WITNESSES, boot, cycle, encode, install, latch, memory_step, patch, prefix_east, stream,
)


class SingleAge(unittest.TestCase):
    def test_literal_and_edge(self):
        for tape in words(4):
            for extra in ("", "01", "11100"):
                row = install(tape, extra, "10110")
                age, b, n = boot(row)
                self.assertEqual((age, b, n), (body(tape)+1, 13+2*len(tape)+len(extra), len(extra)))
                _, raw = sample(row, [(t, b+t, 1) for t in range(48)], "python")
                self.assertEqual("".join(raw), "0011"*12)
                self.assertEqual(row.data[13:], patch(tape, extra))

    def test_reference(self):
        rng = Random(124319)
        for word in words(4):
            if not word:
                continue
            program = latch("010")
            tape = encode(word)
            q = deque(tape)
            prev_time = prev_slot = 0
            extra = "10101"
            for k, e in enumerate(stream(program, install(tape, extra), 500, "python")):
                self.assertEqual(e.age, (body("".join(q))+1) << (3*k))
                self.assertEqual(e.slot % 14, 5 if len(q) <= 10 else 12)
                self.assertEqual((e.slot+14*rng.randrange(10**9)) % 14, e.slot % 14)
                self.assertGreater(e.tick, prev_time)
                self.assertGreater(e.slot, prev_slot)
                self.assertLessEqual(e.tick+abs(e.site-168), UNIT*e.slot+69108)
                self.assertLessEqual(e.tick+abs(e.site-165), UNIT*e.slot+69116)
                self.assertLessEqual(13*e.age+5, e.slot-14*len(extra))
                self.assertLessEqual(e.slot-14*len(extra), 14*e.age+5)
                prev_time, prev_slot = e.tick, e.slot
                self.assertEqual(q.popleft(), e.head)
                if e.head == "1":
                    q.extend(program.rules[k % 8])

    def test_jitter_and_phase(self):
        # Original Lyric dates with the nonnegative, seven-slot delay.
        for tape in words(12):
            rank = len(tape)
            span = 7*UNIT << (40+6*index(rank))
            v = body(tape)+1
            lag = 7*UNIT*(v >> 32)
            self.assertLessEqual(lag, span)
            self.assertEqual(lag % (7*UNIT), 0)
            tick = span*v + 5*UNIT + lag
            self.assertEqual((tick // UNIT) % 14, 5 if len(tape) <= 10 else 12)
            self.assertEqual(tick < (span << 32)+6*UNIT, len(tape) <= 10)
        for rank in range(10):
            for event in background(rank):
                self.assertNotEqual((event.tick() // UNIT) % 14, 5)

    def test_thinning(self):
        for word, expected in [("00000", [410]), ("00100", [])]:
            events = list(stream(latch("010"), install(encode(word)), 500))
            self.assertEqual(len(events), 500)
            self.assertEqual([k for k, e in enumerate(events) if k % 41 == 0 and e.slot % 14 == 5],
                             expected)

    def test_draining(self):
        program = Program(("",))
        for tape in words(5):
            events = list(stream(program, install(tape), 20, "python"))
            self.assertEqual("".join(e.head for e in events), tape)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_backends(self):
        row = install(encode("00100"), "1110")
        program = latch("110")
        self.assertEqual(list(stream(program, row, 80)), list(stream(program, row, 80, "scalar")))

    def test_nonshort_cycles(self):
        self.assertEqual([cycle(w) for w in WITNESSES], [23, 24, 24, 23])
        for word in words(5):
            if len(word) == 5 and word[2] == "1":
                self.assertGreaterEqual(cycle(word), 23)
                row = install(encode(word))
                for event in stream(latch("010"), row, 392, "python"):
                    self.assertEqual(event.slot % 14, 12)
                    self.assertGreater(event.slot, 5)

    def test_lifted_strip(self):
        program = latch("010")
        for h in range(7):
            d = 2**h
            strips = []
            for small in ("00000", "00100"):
                lifted = "".join(c+"0"*(d-1) for c in small)
                tape = encode(lifted)
                self.assertEqual(len(tape), 40*d)
                queue = deque(tape)
                for k in range(200*d+81):
                    if k == 200*(d-1):
                        self.assertEqual(k % 8, 0)
                        self.assertEqual("".join(queue), encode(small))
                    if small == "00100":
                        self.assertGreaterEqual(len(queue), 12)
                    elif k >= 200*d and k % 40 == 0:
                        self.assertEqual(len(queue), 8)
                    if queue.popleft() == "1":
                        queue.extend(program.rules[k % 8])
                row = install(tape, "1010", "101101")
                b, width = 13+2*len(tape)+4, 32*d+5
                _, strip = sample(row, [(t, b+t-width, width+6) for t in range(8)])
                strips.append(strip)
            self.assertEqual(*strips)

    def test_unchanged_slot_collisions(self):
        # Same eight-rule all-copy table, equal calendar rank and phase.
        for p in range(1, 33):
            high = [body("1"*(16*i)) % p for i in range(p+1)]
            j = next(j for j in range(1, p+1) if high[j] in high[:j])
            n = 16*(j-high.index(high[j]))
            short, long = "1", "1"*(n+1)
            k = 17+48*p
            rank = 1+len(long)+k
            self.assertEqual(1+len(short)+k+n, rank)
            self.assertEqual((k+n) % 8, k % 8)
            factor = 7*pow(2, 40+6*index(rank), p)
            self.assertEqual((factor*(body(short)+1)+5) % p,
                             (factor*(body(long)+1)+5) % p)

    def test_register_modes(self):
        from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import latch as release, route

        for k in range(31):
            enabled = k % 14 == 5
            command = (3, 14) if enabled else (4, 10)
            for label in range(4):
                saved = bool(label & 1)
                grant = enabled and bool(label & 2)
                for c, expected in ((release(k), saved or grant), (command, saved and grant)):
                    first, second, final = route(*c, label)
                    self.assertEqual(first == 0, expected)
                    self.assertFalse(expected and second != 0)
                    self.assertEqual(final, 2 if saved or grant else 4)

    def test_western_programs(self):
        from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import route

        for policy in ("release", "confirm", "east", "paired", "heartbeat", "guard"):
            for k in range(21):
                for saved in (False, True):
                    for fresh in (("00", "01", "10", "11") if policy in ("paired", "heartbeat") else ("0", "1")):
                        cmd, label, hit, after = memory_step(policy, k, saved, fresh)
                        first, second, final = route(*cmd, int(label, 2), inverted=policy == "heartbeat")
                        self.assertEqual(first == 0 and second == 0, hit)
                        self.assertEqual(final, 2 if after else 4)
                        if policy == "guard" and k <= 5:
                            self.assertFalse(hit)
                            self.assertEqual(after, k == 4)
                        if policy == "paired" and k == 5:
                            self.assertEqual(hit, saved or fresh == "10")
                        if policy == "heartbeat":
                            self.assertEqual(hit, not (saved or (k % 14 == 5 and fresh == "10")))

    def test_negative_exemplar(self):
        from research.track_lyric.sender.track_lyric_negative import BASE, FIRST, SECOND, example3, reference

        self.assertEqual(example3(), [(0, 0, 0), (1, 0, 0), (2, 1, 0), (0, 0, 0)])
        self.assertEqual((BASE+69193, BASE+69556), (2690633, 2690996))
        self.assertEqual((FIRST, SECOND), (2691955, 2805166))
        self.assertTrue(reference().startswith("0111001000000100000000000000"))

    def test_burst_reference(self):
        from research.track_lyric.gap.track_lyric_burst import CONTACTS, CONTACTS32, MISMATCHES, WORDS, WORDS32, state

        readings = dict(zip(WORDS32, CONTACTS32, strict=True))
        self.assertEqual(tuple(readings[w] for w in WORDS), CONTACTS)
        errors = set()
        for w, raw in readings.items():
            a, b, c, d, e = map(int, w)
            short = len(state(w)) == 8
            self.assertEqual(short, not (a or c or e))
            triggered = raw[0]+raw[2] == "10"
            predicted = (b and not d and e) if a else (not c and not e and not (b and d))
            self.assertEqual(triggered, predicted)
            if triggered != short:
                errors.add(w)
            if not b:
                self.assertEqual(triggered, short)
        self.assertEqual(errors, MISMATCHES)
        self.assertEqual(MISMATCHES, {"01010", "11001", "11101"})

    def test_discarded_letter(self):
        rules = latch("010").rules
        for exponent in range(1, 8):
            factor = 2**exponent
            for b in "01":
                base = "00"+b+"00"
                grown = "".join(c+"0"*(factor-1) for c in base)
                for d in "01":
                    tape = deque(encode(grown[0]+d+grown[2:]))
                    for k in range(200*(factor-1)):
                        if b == "1":
                            self.assertGreaterEqual(len(tape), 12)
                        if tape.popleft() == "1":
                            tape.extend(rules[k % 8])
                    self.assertEqual("".join(tape), encode(base))
        self.assertLess(593404+165, 12+16*38000)
        self.assertLessEqual(38000, 2*2**15)

    def test_positive_taps(self):
        from research.track_lyric.sender.track_lyric_sender import VERTICAL

        self.assertEqual(VERTICAL[486], "0")
        self.assertEqual("".join(VERTICAL[82+505*i] for i in range(8)), "11111111")
        self.assertEqual(UNIT+113211+82+505*7, 641116)
        self.assertEqual(UNIT-1+641116, 1165403)

    def test_three_ray_period(self):
        rng = Random(1928)
        for m in range(1, 5):
            width, period = 3*m, 2**(2*m+1)
            data = "".join(rng.choice("01") for _ in range(width+5))+"1"
            edge = 6
            row = Row(data, edge-len(data)+1)
            _, raw = sample(row, [(t, edge+t-width+1, width) for t in range(2*period)], "python")
            self.assertEqual(raw[:period], raw[period:])

    def test_dyadic_path(self):
        # At x=t−floor(log₂ t)−1, inspect the whole moving suffix to
        # the blank front. Every phase of each tested epoch occurs.
        for n in range(10, 16):
            self.assertLess(n+1, 3*((n-1)//2))
            width = n+2
            mask = (1 << width)-1
            packed = 0b1101011001
            frames = []
            for _ in range(3 << n):
                frames.append(packed)
                packed ^= ((packed << 1) | (packed << 2)) & mask
            epoch = 1 << n
            for age in (0, 17, 923):
                self.assertEqual(set(frames[epoch:2*epoch]),
                                 set(frames[age+epoch:age+2*epoch]))

    def test_common_prefix(self):
        east = prefix_east(0)
        self.assertEqual(east, install(encode("0"*12000)).data[:len(east)])
        self.assertEqual(len(prefix_east(19)), 10148413)
        self.assertLess(19*UNIT+69281, 12+16*672987)
        self.assertEqual(3*312*719+3, 672987)
        base = 2**21
        self.assertEqual(12+16*16*base*(3+32*base), 36028798629576716)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prefix_east(20)
        with self.assertRaises(ValueError):
            boot(Row("0001"))
        with self.assertRaises(ValueError):
            boot(Row("0"*15+"1"))
        with self.assertRaises(ValueError):
            list(stream(latch("0"), install("1"), -1))


if __name__ == "__main__":
    unittest.main()
