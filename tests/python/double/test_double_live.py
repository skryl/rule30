from itertools import product
from unittest import TestCase

from research.double.live.double_live import START, WIDTH, detector, install, probe, replay, seed
from research.double.port.double_port import wide_code
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, words


class LiveCounterTest(TestCase):
    def test_lean_encodings(self):
        # Full patches from #eval (Live.encoder.data (Live.input x y w)).
        for x, y, word, data in (
            (0, 0, 5, 0xaaaab1d37a547215bac376d468807cf45f80489b5b6c9aae95aaaaaaaaaaaaaad),
            (2, 1, 19, int(
                "2aaaaaaaaaac790f5b3cd7d878feb334ea64717f43d774625c244e25a3d5f34c"
                "6b79d69141c4e453464ccf6eff80eb6c4e0268944e0e46119dd87dbf6f8a1c1"
                "ba0a84db84c095de0a7f10f6a23f8cebe2a201226d6db26aba56aaaaaaaaaaaaab9", 16)),
        ):
            row = install(x, y, word)
            size = 2+256*(1+max(x, y))
            self.assertEqual(row, Row(f"{data:0{size+word.bit_length()}b}", 1-size, "10"))
        self.assertEqual(detector(False), f"{0x55555555555555558:067b}")
        self.assertEqual(detector(True), f"{0x15555555555555558:067b}")

    def test_all_short_inputs(self):
        for b, c in product(words(3), repeat=2):
            length = max(len(b), len(c))+2
            trace = replay(seed(b, c, 0x1234567), length, "python")
            pairs = [(x == "1", y == "1") for x, y in
                     zip(b.ljust(length, "0"), c.ljust(length, "0"))]
            self.assertEqual(trace.beads, tuple(pairs))
            self.assertEqual(trace.comparisons,
                             tuple((x and y, x == y, not (x or y)) for x, y in pairs))
            self.assertEqual(trace.events, {
                64*n+59: v for n, ((x, y), (u, v)) in enumerate(zip(pairs, pairs[1:]))
                if x and y and not u
            })

    def test_full_left_return_and_wide_port(self):
        b, c = "1011010", "011001"
        port = wide_code(4, 7, 3, 0xa245)
        row = seed(b, c, port)
        for n in range(9):
            t = 64*n
            tail = seed(b[n:], c[n:])
            # Include the entire evolved patch and a full period farther west.
            lo = row.start-t-2
            _, (actual, right) = sample(row, [(t, lo, 1-lo), (t, 1+t, 30)], "python")
            self.assertEqual(actual, cone(tail, lo, 1))
            self.assertEqual(right, sample(seed("", "", port), [(t, 1+t, 30)])[1][0])

    def test_scalar_and_right_independence(self):
        base = seed("1101", "1011")
        expected = replay(base, 5, "python")
        for right in ("1", "101001", "1101011"):
            row = Row(base.data[:-1], base.start, "10", right)
            self.assertEqual(replay(row, 5), expected)
            hits = {}
            for t, cells in enumerate(row.cone(START, START+WIDTH-1, 128)):
                raw = "".join(map(str, cells))
                if probe(raw) is not None:
                    hits[t] = probe(raw)
                    self.assertEqual(raw, detector(hits[t]))
            self.assertEqual(hits, {t: v for t, v in expected.events.items() if t <= 128})

    def test_inclusive_last_beads(self):
        for x, y in product((0, 1, 2, 7), repeat=2):
            row = install(x, y, 0)
            result = replay(row, max(x, y)+3)
            self.assertEqual(result.events, {64*x+59: x < y} if x <= y else {})
            self.assertEqual(result.comparisons[-1], (False, True, True))

    def test_errors_and_empty_replay(self):
        self.assertEqual(replay(seed("", ""), 0).events, {})
        with self.assertRaises(ValueError):
            seed("02", "0")
        with self.assertRaises(ValueError):
            install(-1, 0)
        with self.assertRaises(ValueError):
            install(1, 0, -1)
        with self.assertRaises(ValueError):
            replay(seed("", ""), -1)
        with self.assertRaises(ValueError):
            probe("001")
