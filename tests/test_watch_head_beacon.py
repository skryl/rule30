import unittest

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Program, words
from research.watch_head.emitter.watch_head_emitter import Book
from research.watch_head.beacon import watch_head_beacon as beacon
from research.watch_head.rom import watch_head_rom as rom


EMPTY = Program(("",)*4)
SAMPLE = Book(EMPTY, Program(("1", "", "", "")))


class Beacon(unittest.TestCase):
    def test_serial_reader_and_all_taps(self):
        for n in range(1, 6):
            c = beacon.clock(n)
            histories = set()
            for z in c.order:
                history = beacon.trace(z)
                histories.add(history)
                self.assertEqual(beacon.recover(history), z)
                self.assertEqual(history, "".join(c.order[(c.phase[z]+t) % c.period][-1]
                                                  for t in range(c.period//2)))
            self.assertEqual(len(histories), 2**n)

    def test_independent_edge_and_handoff(self):
        for z in ("0", "11", "101", "1010"):
            c = beacon.clock(len(z))
            d = beacon.gap(len(z))
            x = beacon.seed(SAMPLE, z)
            times = range(1, 2*c.period+2)
            _, rows = sample(x, [(t, -d-t, c.width) for t in times])
            for i, (a, b) in enumerate(zip(rows, rows[1:])):
                self.assertEqual(a[0], "1")
                self.assertEqual("".join(a[j] for j in c.taps), c.order[(c.phase[z]+i) % c.period])
                for j in c.taps:
                    self.assertEqual(a[j-1], "0")
                    self.assertEqual(int(a[j-2]) ^ int(a[j]), int(b[j]))

    def test_odd_carry_and_bank_pairs(self):
        for n in range(1, 6):
            c = beacon.clock(n)
            table = {z: beacon.key(z, False) for z in c.order}
            self.assertEqual(sum(b for z, b in table.items() if z[-1] == "0") % 2, 1)
            if n >= 2:
                self.assertEqual(len({(table[z], beacon.key(z, True)) for z in c.order}), 4)
            for k in range(n):
                self.assertTrue(any(table[z] != table[z[:k]+"1"+z[k+1:]]
                                    for z in c.order if z[k] == "0"))

    def test_each_input_bit_can_decide_growth(self):
        book = Book(EMPTY, Program(("11",)*4), mask=0)
        for n in range(1, 5):
            outcomes = {}
            for w in words(n):
                if len(w) != n:
                    continue
                x = w+"1"
                p = beacon.program(book, x)
                state = list(p.states(x, len(x)+3))[-1][1]
                expected = "1"*(2*x.count("1")+3) if beacon.key(x, False) else ""
                self.assertEqual(state, expected)
                outcomes[w] = bool(state)
            for k in range(n):
                self.assertTrue(any(outcomes[w] != outcomes[w[:k]+"1"+w[k+1:]]
                                    for w in outcomes if w[k] == "0"))

    def test_returned_clock(self):
        for z, q in (("0", 512), ("1", 8192), ("00", 512), ("10", 8192),
                     ("01", 512), ("11", 512)):
            self.assertEqual(beacon.period(z), q)
            src = beacon.seed(SAMPLE, z)
            d = -src.start
            _, (actual,) = sample(src, [(q, q-d-4, d+5)])
            self.assertEqual(actual, cone(src, -d-4, 1))

    def test_no_upper_archive(self):
        fixed = rom.base(SAMPLE.deck(""))
        tags = []
        for mode in (True, False):
            for w in words(1):
                z = beacon.store(mode, w)
                self.assertFalse(any(z.startswith(v) or v.startswith(z) for v in tags))
                tags.append(z)
                x = beacon.seed(SAMPLE, z)
                self.assertEqual((x.left, x.right), ("0", rom.TAIL))
                self.assertEqual(cone(x, 0, len(fixed.data)), fixed.data)

    def test_stream_on_mixed_counts(self):
        for j in (0, 1, 3, 29, 103):
            for w in words(4):
                if not w:
                    continue
                for p in words(3):
                    v = p if w[0] == "1" else ""
                    for e, o in ((9, 3), (13, 12), (113, 51)):
                        n = (rom.launch(j, w) << e)+(1 << o)
                        fresh, suffix = (rom.bits(x, rom.span(v)) if v else ""
                                         for x in rom.counts(v))
                        text = beacon.rewrite(f"{n:b}"[::-1], fresh, suffix)
                        target = rom.launch(j+1, w[1:]+v)
                        self.assertEqual(int(text[::-1], 2), (target-rom.launch(j, w)) << e)

    def test_missing_clock_and_bad_stream(self):
        for z in ("", "101010"):
            with self.assertRaises(ValueError):
                beacon.lower(z)
        with self.assertRaises(ValueError):
            beacon.recover("101")
        with self.assertRaises(ValueError):
            beacon.rewrite("0010", "", "")

    @unittest.skipUnless(EXE.is_file(), "full native row for a physical command")
    def test_opposite_banks(self):
        _, events = beacon.replay(SAMPLE, "01", "1", 2)
        self.assertEqual([e.tick for e in events], [0, 3584])
        self.assertEqual([e.head for e in events], ["1", ""])
        self.assertEqual([e.bank for e in events], [False, True])

    @unittest.skipUnless(EXE.is_file(), "full native row for a physical command")
    def test_updated_tape(self):
        _, events = beacon.replay(SAMPLE, "00", "1", 3)
        self.assertEqual([e.tick for e in events], [0, 7507456, 7622144])
        self.assertEqual([e.head for e in events], ["1", "1", ""])
        self.assertEqual([e.bank for e in events], [True, False, False])
        self.assertEqual([e.payload for e in events], ["1", "", ""])
        self.assertEqual(events[0].half_width, 512*473+8)
