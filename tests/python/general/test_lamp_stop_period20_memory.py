from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import period20_memory as mem
from research.general.orbits.orbits import EXE, sample


class Period20Memory(TestCase):
    def test_pins_and_backgrounds(self):
        for k in (0, 1, 2, 51, 1000):
            for b, go in product(range(2), repeat=2):
                x = mem.board(k, b, go)
                shield = mem.board(k, b, go, shield=True)
                self.assertEqual(x.data[1:], shield.data[223:])
                self.assertEqual(x[19], 1-b)
                self.assertEqual(x[29+20*k], 1-go)
                for j in range(-246, -204):
                    self.assertEqual(x[j], shield[j])
                    self.assertEqual(x[j], 1-j % 2)
                for j in range(30+20*k, 55+20*k):
                    self.assertEqual(x[j], shield[j])
                    self.assertEqual(x[j], int("01110"[(j-27) % 5]))
                for z, pin in ((mem.board(k, 1-b, go), 19),
                               (mem.board(k, b, 1-go), 29+20*k)):
                    self.assertEqual([i+x.start for i, (r, s) in
                                      enumerate(zip(x.data, z.data)) if r != s], [pin])
        for args in ((-1, 0, 1), (0, 2, 1), (1, 0, -1), (0, 1, 1, 3)):
            with self.assertRaises(ValueError):
                mem.board(*args)

    def test_shield(self):
        for b in (0, 1):
            x = mem.board(0, b, 0, shield=True)
            _, words = sample(x, [(t, t-210, 251) for t in range(81)], "python")
            self.assertEqual(words[40:], words[:-40])
            for t, w in enumerate(words):
                self.assertEqual(w[:9], ("10" if t % 2 == 0 else "01")*4+w[0])

    def test_first(self):
        for k, b, go, shield in product(range(6), range(2), range(2), (False, True)):
            t = 15*k+5
            x = mem.board(k, b, go, shield=shield)
            self.assertEqual(mem.reply(x, t+40, "python")[1],
                             (t, (2*b+3*k) % 4) if go else None)

    def test_delayed_gate(self):
        for n, b, a, go in product((0, 1, 3), range(2), range(2), range(2)):
            k = 4*n+3*a
            x = mem.board(k, b, go)
            t = 15*k+6
            _, words = sample(x, [(t, t+19, 3), (t+1, t+20, 1)], "python")
            self.assertEqual(words[0], f"{1-b}{a}{go & (1-a)}")
            self.assertEqual(words[1], str((1-b) ^ (a | go)))

    def check_visits(self, backend, k, count):
        for b, go, y in product(range(2), repeat=3):
            x = mem.board(k, b, go, y)
            engine, times, snapshots = mem.visits(x, k, count, backend)
            if backend != "python":
                self.assertNotEqual(engine, "python")
            step = mem.STRIDES[k]
            self.assertEqual(times, [step*i+15*k+5 for i in range(count)] if go else [])
            self.assertEqual(len(snapshots), count+1)
            for i, w in enumerate(snapshots):
                alt = go & (i % 2)
                store = b ^ (alt & (1-k))
                target = y ^ (alt & (1-(k & b)))
                self.assertEqual(w, mem.board(k, store, go, target).data)

    def test_live_nand(self):
        for value, control, target in product(range(4), range(2), range(2)):
            row = mem.counter(value, target, control=control)
            _, (marker, after) = sample(row, [(20, 36, 16), (21, 37, 1)], "python")
            z, y = divmod(value, 2)
            self.assertEqual(marker[:4], f"{target ^ (1 ^ z ^ (control & y))}{z}{y}{control}")
            self.assertTrue(marker.startswith(mem.MARKS[1], 5))
            if control:
                self.assertEqual(int(after), target ^ (1-(z & y)))

    @skipUnless(EXE.is_file(), "build orbit_fast for full visits")
    def test_decrement_and_zero(self):
        step = mem.STRIDES[1]
        windows = [(t, t+16, 16) for t in range(8*step+1)]
        for value, target in product(range(4), range(2)):
            x = mem.counter(value, target)
            _, rows = sample(x, windows)
            tests = []
            for i in range(8):
                n = i*step
                v = (value-i) % 4
                self.assertEqual(int(rows[n][1:3], 2), v)
                self.assertEqual(rows[n+20][1:4], rows[n][1:4])
                self.assertEqual(int(rows[n+21][0]), int(rows[n][0]) ^ (v != 3))
            for t, w in enumerate(rows[:-1]):
                if w.startswith(mem.MARKS[1], 5) and w[0] == rows[t+1][0]:
                    tests.append(t)
            self.assertEqual(tests, [step*i+20 for i in (value, value+4)])

    def test_literal_bank(self):
        for z in (0, 1):
            a, b = (mem.bank(2*z+y) for y in (0, 1))
            self.assertEqual(a.left, b.left)
            self.assertEqual(a.right, b.right)
            self.assertEqual([i+a.start for i, (r, s) in
                              enumerate(zip(a.data, b.data)) if r != s], [18])
        for v in range(4):
            x = mem.bank(v)
            self.assertEqual((x[16], x[17], x[18], x[19]), (0, v // 2, v % 2, 1))
            _, (marker, result, launch) = sample(
                x, [(20, 36, 16), (21, 37, 1), (24, 5-400, 416)], "python")
            self.assertEqual(int(marker[1:3], 2), v)
            self.assertTrue(marker.startswith(mem.MARKS[1], 5))
            self.assertEqual(int(result), v != 3)
            self.assertEqual(launch[:-16], mem.PAD*20)
            self.assertEqual(launch[-16:], "0110110010111001" if v == 3 else "0000100011100001")

    def check_bank_trip(self, tiles, backend):
        for v in range(4):
            engine, reports = mem.trip(v, tiles, backend)
            if backend == "auto":
                self.assertNotEqual(engine, "python")
            expected = ("0110110010111001", "0") if v == 3 else ("0000100011100001", "1")
            self.assertEqual(reports, [expected]*tiles)

    def test_bank_trip(self):
        self.check_bank_trip(12, "python")

    @skipUnless(EXE.is_file(), "build orbit_fast for extended bank runs")
    def test_native_bank(self):
        tiles = 8192 if environ.get("RULE30_PERIOD20_WIDE") else 128
        self.check_bank_trip(tiles, "auto")
        for v in range(4):
            windows = [(n*2560+dt, n*2560+dt+16, 16) for n in range(8)
                       for dt in (0, 20, 21)]
            _, rows = sample(mem.bank(v), windows)
            for n in range(8):
                start, mark, later = rows[3*n:3*n+3]
                current = (v-n) % 4
                self.assertEqual(int(start[1:3], 2), current)
                self.assertEqual(mark[1:3], start[1:3])
                self.assertEqual(int(later[0]), int(start[0]) ^ (current != 3))

    def test_short_cycle(self):
        self.check_visits("python", 0, 2)

    @skipUnless(EXE.is_file(), "build orbit_fast for full visits")
    def test_native_visits(self):
        self.check_visits("auto", 0, 32)
        self.check_visits("auto", 1, 4)

    @skipUnless(EXE.is_file() and environ.get("RULE30_PERIOD20_WIDE"),
                "set RULE30_PERIOD20_WIDE=1 for long native cones")
    def test_distant_pin(self):
        k = 8193
        t = 15*k+5
        for b in (0, 1):
            for go in (0, 1):
                engine, answer = mem.reply(mem.board(k, b, go), t, "auto")
                self.assertNotEqual(engine, "python")
                self.assertEqual(answer, (t, (2*b+3*k) % 4) if go else None)


if __name__ == "__main__":
    main()
