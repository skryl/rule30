from itertools import product
import unittest

from research.penta_toll_swift.bounce import penta_toll_swift_boot_down as down
from research.penta_toll_swift.loop import penta_toll_swift_boot_fifo as fifo
from research.penta_toll_swift.bounce import penta_toll_swift_boot_packet as packet
from research.penta_toll_swift.sparse import penta_toll_swift_boot_reach as reach
from research.penta_toll_swift.ripple import penta_toll_swift_boot_ripple as ripple
from research.penta_toll_swift.solo import penta_toll_swift_boot_solo as solo
from research.penta_toll_swift.sync import penta_toll_swift_boot_sync as sync
from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, outgoing
from research.penta_toll_swift.boot.penta_toll_swift_boot import COLD, destination, launch, lead, western
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import ALARM, COMMON, replay as loop
from research.penta_toll_swift.loop.penta_toll_swift_boot_remote import WHEN, replay, tail
from research.general.rule30.rule30 import Row


class BootTests(unittest.TestCase):
    def test_eastern_bounds(self):
        # Try every suffix in every cone through step five.
        for t in range(6):
            expected = {}
            for bits in map("".join, product("01", repeat=2*t+1)):
                row = Row(bits, -t)
                _, right, _ = reach.reach(row, 0, t, backend="python", stride=2)
                self.assertLessEqual(0, right)
                self.assertLessEqual(right, t)
                values = tuple(cell[0] for cell in row.cone(0, 0, t))
                expected[bits] = right, values
            for bits, (right, values) in expected.items():
                start = bits[:t+right+1]
                for tail_bits in map("".join, product("01", repeat=t-right)):
                    self.assertEqual(expected[start+tail_bits], (right, values))

    def test_prescription_or_pickup(self):
        for name, toggle, active, j, first, after in product(
                PAIR, range(2), range(2), range(3), (0, 1, None), (0, 1, None)):
            card = name, toggle, active
            program, menu = (card,)*6, (first, after, None)
            chart, opened = destination(j, program, menu)
            self.assertEqual(opened, j == 2 and after is None)
            if opened:
                self.assertEqual(chart, outgoing(toggle and active))
                continue
            next_value = menu[(j+1)//3]
            _, addr = lead(j+1, card, menu)
            for q, b in product(range(2), repeat=2):
                value = b if next_value is None else next_value
                state = chart[2*q+b]
                self.assertNotEqual(state, 2)
                self.assertEqual((PACKETS[state] >> 4) & 1, value)
                self.assertEqual(state, addr[2*(q ^ (b and toggle and active))+value])

    def test_binary_words(self):
        self.assertEqual([ripple.encode(k) for k in range(5)], ["00", "10", "0110", "1110", "010110"])
        for n in range(32):
            a = ripple.encode(n, 5)
            b = ripple.encode(n, 5, True)
            self.assertEqual(a[1::2], "11110")
            self.assertEqual(b[1::2], "11110")
            self.assertEqual(int(a[::2][::-1], 2), n)
            self.assertEqual(int(b[::2][::-1], 2), 31-n)
        for f in [lambda: ripple.encode(-1), lambda: ripple.encode(0, 0), lambda: ripple.encode(8, 3),
                  lambda: ripple.trial(0, [7]), lambda: ripple.trial(1, [], pairs=0),
                  lambda: ripple.total(-1, 1, []), lambda: ripple.shared(1, 1, []), lambda: ripple.shared(0, 0, []),
                  lambda: ripple.move(-1, 0, []), lambda: ripple.move(2, 0, [], width=1)]:
            with self.assertRaises(ValueError):
                f()

    def test_invalid(self):
        for program, menu in [(COLD, (0,)), (COLD[:1], (0, None)), (COLD, (2, None)),
                              (COLD, (0, 0)), (COLD, ())]:
            with self.assertRaises(ValueError):
                western(program, menu, "auto")
        for opts in [dict(sites=[7]), dict(groups=1), dict(flip=3)]:
            with self.assertRaises(ValueError):
                replay(**opts)
        self.assertEqual(tail([9, 13]), "010001")
        self.assertEqual(COMMON, "000001")
        self.assertEqual(fifo.tail([221, 225]), "10001")
        with self.assertRaises(ValueError):
            fifo.tail([220])
        for opts in [dict(bit=2), dict(bit=0, sweeps=0), dict(bit=0, depth=0),
                     dict(bit=0, depth=5), dict(bit=0, east="2")]:
            with self.assertRaises(ValueError):
                fifo.replay(**opts)
        for opts in [dict(bit=2), dict(bit=0, turns=0), dict(bit=0, east="2"),
                     dict(bit=0, dest=(0, 1, 3, 1)), dict(bit=0, dest=(0, 0, 2, 5)),
                     dict(bit=0, depth=0)]:
            with self.assertRaises(ValueError):
                solo.replay(**opts)
        with self.assertRaises(ValueError):
            solo.select(0, 1, 2)
        for action in (lambda: solo.replay(0, seed=""), lambda: solo.replay(0, twin=True),
                       lambda: solo.grow(0, [], count=-1), lambda: solo.twin(0, -1, []),
                       lambda: solo.unary(0, 0, 2), lambda: down.replay(-1, []),
                       lambda: down.move(0, -1, []), lambda: down.move(1, 0, [], turns=0),
                       lambda: packet.switch(2), lambda: packet.trial(0, "3"),
                       lambda: packet.trial(2, ""), lambda: packet.trial(0, "", turns=0),
                       lambda: down.bounce(-1, 0, []), lambda: down.reflect(0, -1, [])):
            with self.assertRaises(ValueError):
                action()
        for f in solo.direct, solo.pair:
            with self.assertRaises(ValueError):
                f(0, 2)
        with self.assertRaises(ValueError):
            list(solo.survivors(-1))
        for opts in [dict(bit=2), dict(bit=0, open_start=True, packet_only=True),
                     dict(bit=1, tail="3")]:
            with self.assertRaises(ValueError):
                launch(**opts)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class BootRawTests(unittest.TestCase):
    def test_two_live_groups(self):
        blank = replay()
        near = replay([9])
        far = replay([150000])
        self.assertEqual(blank, ("01", "01", "0000001", "0"*18, WHEN))
        self.assertEqual(near, ("10", "10", "0001110", "0"*11+"1000000", None))
        self.assertEqual(far, ("11", "11", "0001111", "0"*11+"1000000", None))
        # Inverting the first pickup on two separate diagnostic runs
        # reverses both held values, including the later raw east bit.
        self.assertEqual(replay(flip=1), ("00", *near[1:]))
        self.assertEqual(replay([9], flip=1), ("11", *blank[1:]))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class LoopRawTests(unittest.TestCase):
    def test_two_sites(self):
        # The singleton site 220 is the operand, site 226 selects polarity.
        for b, c in product(range(2), repeat=2):
            with self.subTest(site220=b, site226=c):
                a = str(int(b == c))
                event = ALARM if b != c else None
                self.assertEqual(loop(b, "00000"+str(c), full=True),
                                 (b, a+"1", str(b)*3+"000"+a*3+"1",
                                  str(b)*3+"0"*17+a+"0"*6, event))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class FIFORawTests(unittest.TestCase):
    def test_three_sweeps(self):
        for sites, depth, words, matches in [
                ([233, 245], 1, ("0000", "1111"), (3, 3)),
                ([224], 1, ("0001", "1111"), (2, 3)),
                ([225], 2, ("0001", "1011"), (1, 1)),
                ([233], 2, ("0101", "1111"), (2, 2)),
                ([], 2, ("0100", "1111"), (1, 2))]:
            for b, pickups in enumerate(words):
                with self.subTest(sites=sites, bit=b, depth=depth):
                    result = fifo.replay(b, fifo.tail(sites), depth=depth)
                    self.assertEqual(result, (pickups, pickups[:-1], pickups[depth:], matches[b]))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class SoloRawTests(unittest.TestCase):
    def test_direct(self):
        for a, b in product(range(2), repeat=2):
            with self.subTest(site220=a, site237=b):
                word = f"{a}{b}" * 2
                self.assertEqual(solo.direct(a, b, turns=5), (word+"11", word+"1", 2+a+a*b))

    def test_remote_markers(self):
        # With C=0 these are exactly the four original Direct rows.
        for insert, table in [
                (True, ["010111", "011011", "111101", "111111"]),
                (False, ["010111", "010110", "111111", "111111"])]:
            for a, b in product(range(2), repeat=2):
                with self.subTest(insert=insert, site220=a, site237=b):
                    word = table[2*a+b]
                    depth = 3 if b and insert else 2
                    count = next((j for j in range(6-depth) if word[j] != word[j+depth]),
                                 6-depth)
                    self.assertGreaterEqual(count, depth)
                    self.assertEqual(solo.select(a, b, 1, insert=insert),
                                     (word, word[:-1], count))

    def test_unary_depth(self):
        words = ["0001101", "0101110", "0101011", "0110111",
                 "1111111", "1111010", "1111111", "1111111"]
        counts = [2, 2, 4, 3, 6, 2, 5, 4]
        for a, b, c in product(range(2), repeat=3):
            i = 4*a+2*b+c
            with self.subTest(a=a, b=b, c=c):
                self.assertEqual(solo.unary(a, b, c), (words[i], words[i][:-1], counts[i]))
                self.assertGreaterEqual(counts[i], 1+b+c)

    def test_growing_queue(self):
        sites = [223, 225, 226, 228, 231]
        low = solo.grow(0, sites, turns=8)
        high = solo.grow(1, sites, turns=8)
        self.assertEqual(low, ("001011001", ("01", "01", "1", "01", "1", "1", "01", "01"),
                               7, "11101"))
        self.assertEqual(high, ("1"*9, ("1",)*8, 8, "1"))
        five = solo.grow(0, [222, 225, 227, 228, 229, 182920], turns=16)
        self.assertEqual(five.pickups, "00101101110111101")
        self.assertEqual((five.processed, five.pending), (16, "1111101"))
        self.assertEqual("".join(five.sent[:15]), "01011011101111011111")

    def test_two_counters(self):
        for a, b, sites, reads, after in [
                (0, 0, [221, 228], "000110110", "0111101111"),
                (0, 1, [222, 225, 227, 228, 229, 182920], "00101101110", "01111011111"),
                (1, 0, [221, 222, 224, 225, 227, 228, 231], "01001110111", "01111101111"),
                (1, 1, [223, 224, 225, 226, 228, 229, 230], "0101011101111", "011111011111")]:
            turns = len(reads)-1
            with self.subTest(x=a, y=b):
                result = solo.twin(a, b, sites, turns=turns)
                self.assertEqual(result.pickups, reads)
                self.assertEqual(result.processed, turns)
                self.assertEqual(result.pending, after)

    def test_countdown(self):
        for n, sites, reads, first in [
                (0, [], "01", 348),
                (1, [225, 226, 227], "1001", 139422),
                (2, [223, 101890], "1101001", 348033),
                (3, [224, 225, 226, 211700], "11101101001", 626181)]:
            with self.subTest(x=n):
                queue, signals, when = down.replay(n, sites)
                self.assertEqual(queue.pickups, reads)
                self.assertEqual(queue.processed, len(reads)-1)
                self.assertEqual(queue.pending, "0")
                self.assertEqual(signals, "0"*(len(reads)-2)+"1")
                self.assertEqual(when, first)
                self.assertEqual("".join(queue.sent), reads[n+1:-1]+"0")
        queue, signals, when = down.replay(3, [224, 225, 226])
        self.assertEqual((queue.pickups, queue.processed), ("11101101111", 8))
        self.assertEqual((signals, when), ("0"*10, None))

    def test_transfer(self):
        queue, signals, when = down.move(0, 0, [221, 222, 226, 229], turns=4)
        self.assertEqual((queue.pickups, queue.processed), ("00101", 4))
        self.assertEqual((signals, when), ("1100", 69885))
        queue, signals, when = down.move(1, 0, [225, 226, 227, 103260])
        self.assertEqual((queue.pickups, queue.processed), ("10010001", 7))
        self.assertEqual("".join(queue.sent[:5]), "00110")
        self.assertEqual((signals, when), ("0010011", 417570))

        queue, signals, when = down.move(1, 1, [225, 228, 99232])
        self.assertEqual((queue.pickups, queue.processed), ("100110001", 8))
        self.assertEqual("".join(queue.sent[:6]), "001110")
        self.assertEqual((signals, when), ("00100011", 487107))
        queue, signals, when = down.move(1, 1, [225, 228])
        self.assertEqual((queue.pickups, queue.processed), ("100111111", 5))
        self.assertEqual((signals, when), ("00100000", None))

    def test_eastern_cutoff(self):
        self.assertEqual(reach.replay(1, [225, 226, 227, 88000, 105000]),
                         ("100", 139294, 88216, 88168, (225, 226, 227, 88000)))

    def test_clock(self):
        self.assertEqual(sync.replay(1, [225, 226, 227]),
                         (208610, "100", (0, 69537, 139074), (139074,), ()))
        self.assertEqual(sync.replay(0, [221, 222, 226, 229], turns=2),
                         (139073, "00", (0, 69537), (0, 69537), (0,)))

    def test_reversals(self):
        sites = [223, 224, 225, 226, 227, 228, 111947, 123757]
        queue, signals, reports = down.bounce(0, 0, sites)
        self.assertEqual((queue.pickups, queue.processed), ("0010010001", 9))
        self.assertEqual((signals, reports), ("100010010", (69881, 556640)))
        self.assertEqual(queue.pending, "110010")
        self.assertEqual("".join(queue.sent[:2]), "010")
        self.assertEqual("".join(queue.sent[2:7]), "00110")
        self.assertEqual("".join(queue.sent[7:]), "010")
        queue, signals, reports = down.bounce(0, 0, sites[:-1])
        self.assertEqual((queue.pickups, queue.processed), ("0010010011", 8))
        self.assertEqual((signals, reports), ("100010010", (69881,)))
        queue, signals, reports = down.bounce(0, 0, sites[:-2])
        self.assertEqual((queue.pickups, queue.processed), ("0010011111", 6))
        self.assertEqual((signals, reports), ("100010000", (69881,)))

        # More distant markers extend the same physical run to fourteen ordered heads.
        queue, signals, reports = down.bounce(0, 0, sites+[188406, 199852], turns=15)
        self.assertEqual((queue.pickups, queue.processed), ("0010010001100111", 14))
        self.assertEqual(queue.pending, "010011")
        self.assertEqual((signals, reports), ("100010010000100", (69881, 556640)))

    def test_reflection(self):
        # Keep everything east of site 220 fixed, with no high site after 230.
        for x, bits, signals, dates in [
                (0, "11011011111", "1000100101", (69882, 556641)),
                (1, "01101111111", "0010010101", (417567, 556641))]:
            raw, queue, zeros, reports = down.reflect(x, 0, packet.COMMON, turns=10)
            self.assertEqual((raw, zeros, reports), (bits, signals, dates))
            self.assertEqual((queue.processed, queue.pending), (9-2*x, "110010"))
            self.assertNotEqual(queue.pickups[queue.processed], queue.pending[0])
        # The second pair for X=1 occurs beyond FIFO failure.
        self.assertEqual(down.reflect(1, 0, packet.COMMON, turns=7).confirmed, (417567,))

    def test_packet_blank(self):
        for b, raw, n in [(0, "0111111011", 3), (1, "1101101011", 7)]:
            result = packet.trial(b, "")
            self.assertEqual((result.raw, result.queue.processed), (raw, n))
            self.assertEqual(result.raw[2:6], str(1-b)+"11"+str(1-b))
            self.assertNotEqual(result.queue.pickups[n], result.queue.pending[0])

    def test_packet_gate(self):
        self.assertEqual([j+8 for j, (u, v) in enumerate(zip(packet.switch(0), packet.switch(1)))
                          if u != v], [29])
        self.assertEqual([j for j, (u, v) in enumerate(zip(packet.header(0, 0), packet.header(0, 1)))
                          if u != v], [2, 4, 6])
        for a, b, reads, n in [(0, 0, "0110111111", 7), (0, 1, "1111111111", 2),
                               (1, 0, "0111110111", 3), (1, 1, "1101101111", 9)]:
            with self.subTest(site29=1-a, packet=b):
                raw, queue, reports = packet.trial(b, packet.switch(a))
                self.assertEqual((raw, queue.processed), (reads, n))
                self.assertEqual(raw[1:3], "1"+str(1-a*b))
                if a == b:
                    self.assertEqual(queue.pending, "110010")
                    self.assertEqual(reports, (69538 if b else 417223, 556297))

    def test_ripple(self):
        blank = ripple.trial(2, [])
        self.assertEqual((blank.raw, blank.counters, blank.processed), ("0110111111", (2, 3), 3))
        grow = ripple.trial(0, [8, 11])
        self.assertEqual((grow.raw, grow.counters), ("0010011111", (0, 1, 2)))
        self.assertEqual((grow.sent[:2], grow.overflow), (("10", "0110"), (208615,)))
        down = ripple.trial(1, [8, 11], down=True)
        self.assertEqual((down.raw, down.sent, down.overflow), (grow.raw, grow.sent, grow.overflow))
        self.assertEqual((down.processed, down.counters), (2, (1, 0)))
        carry = ripple.trial(7, [10])
        self.assertEqual((carry.raw, carry.counters), ("1111101111", (7, 8)))
        self.assertEqual((carry.pending, carry.overflow), ("01010110", (347689,)))
        both = ripple.shared(1, 0, [8, 11])
        self.assertEqual((both.raw, both.processed, both.pending), ("0010", 2, "0110"))
        self.assertEqual((both.counters, both.overflow), (((1, 0), (0, 1), (0, 2)), (208615,)))
        pin = ripple.total(1, 0, [30])
        self.assertEqual((pin.raw, pin.processed, pin.pending), ("01101110", 4, "010110"))
        self.assertEqual((pin.counters, pin.overflow), (both.counters, (486763,)))
        self.assertEqual(blank.raw[:7], pin.raw[:7])
        self.assertNotEqual(blank.raw[7], pin.raw[7])
        transfer = ripple.move(0, 0, [8, 11])
        self.assertEqual((transfer.raw, transfer.counters, transfer.overflow),
                         ("0010", ((0, 0), (0, 1)), (208615,)))
        full = ripple.trial(0, range(12, 19), pairs=7)
        self.assertEqual((full.raw, full.feedback), ("00100110111011", "11011011010101"))
        self.assertEqual((full.processed, full.pending), (6, "010110"))
        self.assertEqual(full.counters, (0, 1, 2, 3, 4))
        self.assertEqual(full.overflow, (208615, 764911))
        self.assertEqual("".join(full.sent[:6]), "1001101110010110")
        self.assertNotEqual(full.raw[12:14], full.pending[:2])

    def test_double_transfer(self):
        sites = [223, 79620, 118287, 140729, 173129, 199187, 226476]
        queue, signals, when = down.move(2, 0, sites)
        self.assertEqual((queue.pickups, queue.processed), ("110010100110001", 14))
        self.assertEqual((signals, when), ("00010000100011", 904329))
        self.assertEqual("".join(queue.sent[:6]), "100110")
        self.assertEqual("".join(queue.sent[6:12]), "001110")
        self.assertEqual(queue.pending, "1110011011")
        queue, signals, when = down.move(2, 0, sites[:-1])
        self.assertEqual((queue.pickups, queue.processed), ("110010100110011", 13))
        self.assertEqual((signals, when), ("00010000100010", None))

    def test_turnaround(self):
        sites = [221, 222, 226, 229, 86930, 147677]
        queue, signals, when = down.move(0, 0, sites, turns=16)
        self.assertEqual((queue.pickups, queue.processed), ("00100110110011111", 15))
        self.assertEqual((signals, when), ("1100100000010000", 69885))
        self.assertEqual("".join(queue.sent[:4]), "0110110")
        self.assertEqual("".join(queue.sent[:8])[4:], "11001110")
        self.assertEqual(queue.pending, "01001111")
        shorter = down.move(0, 0, sites[:-1], turns=10)
        self.assertEqual((shorter.queue.pickups, shorter.queue.processed), ("00100110111", 10))
        self.assertEqual(shorter.first, when)
        longer = down.move(0, 0, sites+[286131], turns=17)
        self.assertEqual((longer.queue.pickups, longer.queue.processed), ("001001101100111011", 17))
        self.assertEqual("".join(longer.queue.sent[8:16]), "10011110")
        self.assertEqual(longer.queue.pending, "0011110")

    def test_timed(self):
        for a, b in product(range(2), repeat=2):
            with self.subTest(site220=a, second=b):
                word = f"{a}{b}" * 2
                self.assertEqual(solo.pair(a, b, turns=4),
                                 (word[:3]+str(1-b)+"1", word, word, 2))

    def test_three_rotations(self):
        east = fifo.tail([221, 222, 223, 224, 227])
        for a, word in enumerate(("010101011", "111111111")):
            with self.subTest(site220=a):
                self.assertEqual(solo.replay(a, east, turns=8), (word, word[:-1], 6+a))


if __name__ == "__main__":
    unittest.main()
