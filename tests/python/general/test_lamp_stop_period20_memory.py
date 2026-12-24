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
