from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import header, launch
from research.compass_queue.splice.compass_queue_splice import Calibrated, encode, mount, replay
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


class TestQueueSplice(TestCase):
    def test_seed_and_exterior(self):
        p = Program(("0",))
        q = Board(0, header(p))
        for word in ("", "0", "1"):
            seed, row = encode(p, word, keep=2, backend="python")
            self.assertEqual(seed.start, -q.distance(2)-len(word))
            self.assertTrue(seed.data.startswith(word))
            self.assertEqual((row.left, row.right), ("00111", "0"))
            t = q.P*launch(0, word)
            self.assertEqual(row.start, seed.start-3*t)
            lo, hi = row.start-71, len(q.header)+41
            _, (actual,) = sample(seed, [(t, lo+t, hi-lo)], "python")
            self.assertEqual(cone(row, lo, hi), actual)

    def test_calibration(self):
        p = Program(("",))
        q = Board(0, header(p))
        for keep in (0, 2):
            seen = set()
            for payload in map("".join, product("01", repeat=3)):
                seed = mount(p, payload, keep)
                obs = Calibrated(seed, seed, 1, len(header(p)))
                taps = [obs.site(q, j) for j in range(6)]
                self.assertTrue(all(a>b for a, b in zip(taps, taps[1:])))
                self.assertEqual(taps[:keep+1], [-q.distance(i) for i in range(keep+1)])
                seen.add(tuple(taps))
                for j in range(4):
                    for u in range(17):
                        self.assertEqual(obs.band(q, q.P*u, j) == obs.target(q, j),
                                         u % (1 << j) == 0)
                        if u % (1 << j) == 0:
                            self.assertEqual(obs.ray(q, q.P*u, j), str(u >> j & 1))
                obs.verify()
            self.assertGreater(len(seen), 1)

    def test_contents_change_contacts(self):
        p = Program(("0",))
        _, first, a = replay(p, "1", steps=3)
        _, second, b = replay(p, "1", steps=3, payload="1011001")
        self.assertEqual([e.head.bit for e in first], ["1", "0", None])
        self.assertEqual([e.head for e in first], [e.head for e in second])
        self.assertEqual([e.end for e in first], [2112, 3648, 15936])
        self.assertNotEqual(first[0].saved, second[0].saved)
        self.assertEqual((a[0], a[3], b[0], b[3]), (-15, -23, -15, -31))

    def test_pop_and_append(self):
        p = Program(("0",))
        _, events, _ = replay(p, "10", steps=2, payload="011100")
        self.assertEqual([pop.bit for pop in events[0].search], ["0", None])
        self.assertEqual((events[1].head.address, events[1].head.bit), (3, "0"))

    def test_marked_instruction(self):
        p = Program(("", ""))
        for word, expected in (("", None), ("0", None), ("1", 64)):
            seed, row = encode(p, word)
            obs = Calibrated(row, seed, 2, len(header(p)))
            self.assertEqual(obs.marked(0), expected)
            self.assertIsNone(obs.marked(1))
            obs.verify()

    def test_bad_arguments(self):
        p = Program(("0",))
        with self.assertRaises(ValueError):
            mount(p, "2")
        with self.assertRaises(ValueError):
            mount(p, "", -1)
        with self.assertRaises(ValueError):
            replay(p, "1", steps=0)

    def test_free_short_words_on_unmarked_zero(self):
        # This single input never sees a marked one. Even so it already
        # contains all spatial and all temporal words of length twelve.
        _, row = encode(Program(("0",)), "0")
        _, windows = sample(row, [(t, row.start, len(row.data)) for t in range(104)])
        spatial = {v[i:i+12] for v in windows[:89] for i in range(len(v)-11)}
        temporal = {v[i:i+12] for bits in zip(*windows)
                    for v in ["".join(bits)] for i in range(len(v)-11)}
        self.assertEqual((len(spatial), len(temporal)), (4096, 4096))
