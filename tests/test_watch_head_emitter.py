import unittest

from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Program, words
from research.watch_head.emitter import watch_head_emitter as emitter
from research.watch_head.rom import watch_head_rom as rom


EMPTY = Program(("",)*4)
SAMPLE = emitter.Book(EMPTY, Program(("1", "", "", "")))
GROWTH = emitter.Book(Program(("", "1", "", "1")), Program(("11", "", "11", "")))


class ActiveProgram(unittest.TestCase):
    def test_one_literal(self):
        a = emitter.base(SAMPLE, "101", False)
        b = emitter.base(SAMPLE, "101", True)
        self.assertEqual(a.start, -2)
        self.assertEqual([a.start+i for i, (u, v) in
                          enumerate(zip(a.data, b.data, strict=True)) if u != v], [-1])
        self.assertEqual((a.left, a.right), ("0", rom.TAIL))
        self.assertEqual((b.left, b.right), (a.left, a.right))

    def test_each_ray(self):
        tests = []
        for depth in range(8, 257):
            t = ((1 if depth % 2 else 4)+depth)//2
            tests.append((t, t-depth, 1))
        tests.sort()
        for c in (False, True):
            x = emitter.base(SAMPLE, "011", c)
            _, raw = sample(x, tests)
            self.assertEqual(raw, [str(int(c) ^ (t & 1)) for t, _, _ in tests])

    def test_calibration(self):
        for c, depths in ((False, [11, 17, 18, 26, 27, 29, 31]),
                          (True, [11, 12, 14, 18, 19, 21, 23])):
            self.assertEqual([emitter.depth(c, k) for k in range(7)], depths)
            x = emitter.base(SAMPLE, "111", c)
            ts = [rom.P << k for k in range(7)]
            _, raw = sample(x, [(t, t-64, 62) for t in ts])
            self.assertEqual([64-b.rindex("1") for b in raw], depths)

    def test_all_masks(self):
        for m in range(16):
            p = emitter.Book(EMPTY, EMPTY, mark=3, mask=m)
            for c in (False, True):
                for j in range(4):
                    for w in ("", "0", "1"):
                        s = rom.launch(j, w)
                        x = emitter.panel(p, "000", c, s)
                        reader = emitter.Reader(x)
                        out = reader.issue(0)
                        pulse = w == "1" and bool(m >> j & 1)
                        self.assertEqual((out.head, out.pulse, out.wait, out.bank),
                                         (w, pulse, 15*pulse, pulse ^ c))
                        self.assertEqual(out.marked, j == 3 and w == "1")
                        if m == 7 and w == "1":
                            # This clipped panel contains only the near circuit.
                            rom.Reader.verify(reader, "python")

    def test_interleaved(self):
        p = emitter.Book(Program(("001", "1001", "", "011")),
                         Program(("1001", "", "0", "1")), mark=1, mask=9)
        tiles = p.deck("110")
        self.assertEqual(tiles[0], 9)
        for b, bank in enumerate((p.low, p.high)):
            for i, value in enumerate(rom.cards(bank, "110", p.mark)):
                self.assertEqual(tiles[emitter.place(bool(b), i)], value)
        for j in (0, 1, 2, 3, 10, 1001):
            for c in (False, True):
                for w in ("1", "110", "0", ""):
                    x = emitter.panel(p, "110", c, rom.launch(j, w))
                    out = emitter.Reader(x).issue(0)
                    v = p.program(c).rules[j % 4] if w.startswith("1") else ""
                    self.assertEqual((out.payload, out.fresh, out.suffix), (v, *rom.counts(v)))

    def test_archive(self):
        for u in ("", "0", "1", "0011"):
            x = emitter.base(SAMPLE, u, True)
            for b, table in enumerate((SAMPLE.low, SAMPLE.high)):
                i = len(rom.cards(table, u, 0))-len(u)-1
                for k in range(len(u)+1):
                    off = rom.SOCKET+rom.WIDTH*emitter.place(bool(b), i+k)+150
                    self.assertEqual(cone(x, off, off+2), "1"+u[k] if k < len(u) else "00")

    def test_edge_and_short_read(self):
        for c in (False, True):
            x = emitter.encode(SAMPLE, "", c)
            self.assertEqual((x.start, x.left, x.right), (-964, "0", rom.TAIL))
            self.assertEqual(x[x.start], 1)
            self.assertEqual(x[x.start+3], x[-1])
            self.assertEqual(x[-1], int(not c))
            self.assertEqual(emitter.replay(SAMPLE, "", c)[1][0].output.head, "")

    @unittest.skipUnless(EXE.is_file(), "long independent native replay")
    def test_two_successors(self):
        _, a = emitter.replay(SAMPLE, "1", False)
        _, b = emitter.replay(SAMPLE, "1", True)
        self.assertEqual([e.tick for e in a], [0, 469216, 476384])
        self.assertEqual([e.tick for e in b], [0, 224])
        self.assertEqual([e.output.wait for e in a], [15, 0, 0])
        self.assertEqual([e.output.bank for e in a], [True, False, False])
        self.assertEqual([e.output.bank for e in b], [False, True])
        self.assertEqual([e.output.head for e in a], ["1", "1", ""])
        self.assertEqual(a[0].returns, 458)

    def test_growth_source(self):
        self.assertEqual(GROWTH.program(True), EMPTY)
        for word in words(5):
            for c in (False, True):
                last = list(GROWTH.program(c).states(word, 32))[-1][1]
                self.assertEqual(last == "", c or "1" not in word)
        for n in range(3):
            for step, (phase, word) in enumerate(GROWTH.program(False).states("0"+"1"*(n+1), 32)):
                if not step:
                    continue
                k = step-1
                self.assertEqual(word, "1"*(n+1+k//2))
                self.assertEqual(phase, step % 4)

    def test_reject(self):
        with self.assertRaises(ValueError):
            emitter.Book(EMPTY, Program(("",)))
        with self.assertRaises(ValueError):
            emitter.Book(EMPTY, EMPTY, mask=16)
        with self.assertRaises(ValueError):
            emitter.Reader(emitter.panel(SAMPLE, "", False, 1), 6)
        with self.assertRaises(ValueError):
            emitter.depth(False, -1)
        with self.assertRaises(ValueError):
            emitter.replay(SAMPLE, "", False, steps=0)
