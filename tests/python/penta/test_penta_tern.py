"""Independent checks of literal-copy halting with a moving packet."""
import unittest
from collections import Counter

from research.general.orbits.orbits import EXE
from research.penta.tern.penta_tern import Board, PACKETS, TRANSFER, contact, initial
from research.penta.triad.penta_triad import base, encode, live, visit


def restricted():
    a = base(encode(0, 0, 0))[0]  # L toggles the carry and disappears
    b = base(encode(2, 0, 0))[0]  # halt reports only on carry zero
    return Board(TRANSFER, [(False, a), (False, b), (True, b)])


class Tern(unittest.TestCase):
    def test_contacts(self):
        for q, packet in enumerate(PACKETS):
            for east in (0, 1, 0x1FFFFF, 0x132981):
                self.assertEqual(contact(packet, 0, east),
                                 (PACKETS[(q+3) % 5], int(q == 4)))
                self.assertEqual(contact(packet, 1, east),
                                 (PACKETS[(0, 1, 4, 3, 2)[q]], 0))

    def test_all_labels(self):
        p = TRANSFER+(("incX", 2), ("decY", 3, 1))
        board = Board(p)
        self.assertEqual(len(board.keys), 276*len(p))
        for key in (None, *range(len(board.keys))):
            for q in (False, True):
                packet = PACKETS[q]
                token = None if key is None else board.keys[key][1]
                a, out, alarm = visit(p, q, token)
                kids = tuple(None if v is None else board.index[q, v] for v in out)
                want = (PACKETS[a], kids, alarm)
                self.assertEqual(board.sparse(packet, key), want)
                if key is None or key % 113 == 0:
                    self.assertEqual(board.full(packet, key), want)
        self.assertTrue(all(v <= 63 for k, v in Counter(board.pins).items() if k is not None))
        self.assertTrue(all(board.pins[j] is None for j in board.taps))


    def test_reports(self):
        b = Board(TRANSFER)
        self.assertEqual(len(b.pins), 42550)
        self.assertEqual(next(iter(b.taps)), 224)
        for pc, x, y, n in [(0, 0, 0, 1500), (0, 1, 0, 5000), (2, 2, 3, 80)]:
            raw = b.shuttle(initial(b, pc, x, y), n)
            hits = []
            for j, (r, (_, q, out, seen)) in enumerate(zip(raw, live(TRANSFER, pc, x, y, n))):
                self.assertEqual(r.packet, PACKETS[q])
                self.assertEqual(tuple(None if k is None else b.keys[k][1] for k in r.children), out)
                self.assertEqual(r.alarm, seen)
                if seen:
                    hits.append(j)
            if not pc and not x:
                self.assertEqual(hits[0], 481)
                self.assertGreater(len(hits), 1)
            if not pc and x:
                self.assertFalse(hits)

    def test_copy_dates(self):
        b = restricted()
        s, past = b.layout([0, 1, 0, 1], 17)
        self.assertEqual(s.block, len(b.pins)*17)
        self.assertTrue(all(t % 39 == 8 and x == -18*(t//39)-1
                            for t, x, w, *_ in s.events if w == 1))
        samples = {k: j for j, taps in enumerate(past) for key, k in taps.items()
                   if key != -1 and key != "packet"}
        for t, x, w, *values in s.events:
            if w:
                continue
            j = t//(39*len(b.pins))
            self.assertEqual(t % 39, 0)
            self.assertEqual(x, -18*(t//39)-1)
            v, = values
            if j < 4:
                self.assertEqual(v, 1)
            else:
                self.assertEqual(samples[v], (j-4)//3)
                k = b.pins[(t//39) % len(b.pins)]
                self.assertEqual(v, past[(j-4)//3][(j-4) % 3, k])


    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the large whole-cone test")
    def test_whole_cone(self):
        b = restricted()
        initial_keys = [0, 1, 0, 1]
        _, raw = b.cone(initial_keys, 14)
        self.assertEqual(raw, list(b.shuttle(initial_keys, 14)))
        self.assertEqual([r.packet for r in raw[:4]], [238, 238, 78, 78])
        self.assertEqual([j for j, r in enumerate(raw) if r.alarm], [3, 7, 13])
        self.assertEqual(raw[1].children, (2, None, None))
        self.assertEqual(raw[7].children, (1, None, None))

    def test_python_cone(self):
        b = restricted()
        _, raw = b.cone([0], 1, "python")
        self.assertEqual(raw, [(238, (None, None, None), False)])

    def test_reject(self):
        b = restricted()
        with self.assertRaises(ValueError):
            b.sparse(123, 0)
        with self.assertRaises(ValueError):
            list(b.shuttle([4], 1))
        with self.assertRaises(ValueError):
            b.layout([], 3)
