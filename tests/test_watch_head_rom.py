import unittest

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Program, Row, words
from research.watch_head.rom import watch_head_rom as rom


class PhysicalTable(unittest.TestCase):
    def test_all_masks(self):
        cards = tuple(range(16))
        original = rom.base(cards)
        windows = []
        for s in range(15):
            t = rom.P*s+1
            windows.extend([(t, t, len(original.data)), (t+1, t+1, len(original.data))])
        _, raw = sample(original, windows)
        for s in range(15):
            panel = rom.panel(cards, s)
            self.assertEqual(raw[2*s], cone(panel, 0, len(original.data)))
            for i in cards:
                ray = rom.mark_ray(i)
                held = raw[2*s][ray] == raw[2*s+1][ray]
                self.assertEqual(rom.decision(panel, i), held)
                if s in (8, 1, 2, 4):
                    self.assertEqual(held, bool(i >> (8, 1, 2, 4).index(s) & 1))
                if s in (0, 5, 10):
                    self.assertFalse(held)

    def test_socket(self):
        x = rom.base((11, 3, 8, 0))
        widths = len(x.data)+450
        _, (before, halfway, reset) = sample(x, [(t, t, widths) for t in (0, 15, 30)])
        self.assertEqual(before, reset)
        self.assertEqual(max(i for i in range(widths) if before[i] != halfway[i]), 17)
        self.assertEqual(len(rom.TAIL), 450)
        self.assertEqual(len(rom.HEADER), 479)

    def test_archive(self):
        program = Program(("10", "", "0", "1"))
        for w in ("", "0", "10", "0101"):
            tiles = rom.cards(program, w, 2)
            x = rom.base(tiles)
            start = len(tiles)-len(w)-1
            for i in range(len(w)+1):
                j = rom.SOCKET+(start+i)*rom.WIDTH+150
                self.assertEqual(cone(x, j, j+2), "1"+w[i] if i < len(w) else "00")
            for phase, s in enumerate((8, 1, 2, 4)):
                panel = rom.panel(tiles, s)
                self.assertEqual([rom.decision(panel, start+i) for i in range(len(w)+1)],
                                 [phase == 0 or b == "1" for b in w]+[False])

    def test_bits_and_counts(self):
        for w in words(6):
            self.assertEqual(rom.body(w) % 2, 0)
            for i, b in enumerate(w):
                self.assertEqual((rom.body(w) >> (5*i+1)) & 1, 1-int(b))
            for v in words(2):
                n = rom.counts(v)[bool(w)]
                self.assertEqual(rom.body(w+v)-rom.body(w), n << (5*max(0, len(w)-1)))
                if w:
                    self.assertEqual(n % 4, 0)

    def test_arbitrary_commands(self):
        program = Program(("110101", "", "0010", "1"))
        tiles = rom.cards(program, "1100", 1)
        for j in (0, 1, 2, 3, 4, 67, 1009):
            for w in ("", "00", "1", "11010100100"):
                panel = rom.panel(tiles, rom.launch(j, w))
                reader = rom.Reader(panel)
                cmd = reader.issue(0)
                v = program.rules[j % 4] if w.startswith("1") else ""
                self.assertEqual(cmd, rom.Output(w[:1], j % 4 == 1 and w.startswith("1"),
                                                 v, *rom.counts(v)))
                reader.verify("python")

    def test_terminal(self):
        """Use a clipped lower register for an inexpensive direct end test."""
        p = Program(("",)*4)
        for w in ("1", "01", "11"):
            s = rom.launch(0, w)
            t = rom.P*s+1
            hi = rom.panel(rom.cards(p, w, 0), s)
            low = rom._advance(1 << 64, 64, t) & ((1 << 64)-1)
            reader = rom.Reader(Row(rom.bits(low, 64)+hi.data, -64, "0", hi.right), 64)
            for k in range(1, len(w)+1):
                stop = reader.wait(0, k)
                self.assertEqual(stop, rom.P*(rom.launch(k, w[k:])-s))
                self.assertEqual(reader.window(stop, 12), str(int(k == len(w))))

    def test_install_and_blank(self):
        p = Program(("",)*4)
        x = rom.encode(p, "", 1)
        self.assertEqual((x.start, x.left, x.right), (-2*(32*15+1), "0", rom.TAIL))
        self.assertEqual(x[x.start], 1)
        self.assertEqual(rom.replay(p, "", 3)[1][0].output.head, "")

    @unittest.skipUnless(EXE.is_file(), "long independent native replay")
    def test_write_and_read(self):
        p = Program(("1", "", "", ""))
        _, events = rom.replay(p, "1", 0, 3)
        self.assertEqual([e.tick for e in events], [0, 469216, 476384])
        self.assertEqual([e.output.head for e in events], ["1", "1", ""])
        self.assertEqual(events[0].returns, 458)
        self.assertFalse(events[1].output.marked)

    def test_reject(self):
        with self.assertRaises(ValueError):
            rom.cards(Program(("1",)), "1", 0)
        with self.assertRaises(ValueError):
            rom.launch(-1, "")
        with self.assertRaises(ValueError):
            rom.panel((), -1)
        with self.assertRaises(ValueError):
            rom.base((16,))
        with self.assertRaises(ValueError):
            rom.replay(Program(("",)*4), "", steps=0)
        with self.assertRaises(ValueError):
            rom.Reader(Row("1"))
