import itertools
import os
import unittest

from research.double_relay_bobbin_track.switchback_jump.double_relay_bobbin_track_switchback_jump import (
    ALERT, BRIDGE, DUE, GAPS, KEYS, LEAD, PARITY, PORT, SLOT, TICK, board, check,
    dispatch, evaluate, join, replay,
)


class JumpTests(unittest.TestCase):
    def test_all_maps(self):
        check()
        self.assertEqual(SLOT-BRIDGE, 13570)
        self.assertEqual(len(set(KEYS)), 16)
        self.assertEqual(dispatch(6), PARITY)
        for mask in range(16):
            words = dispatch(mask)
            for b, v in itertools.product(range(2), repeat=2):
                self.assertEqual(evaluate(words[0], 1, b), b)
                self.assertEqual(evaluate(words[1+b], b, v), evaluate(mask, b, v))
                for old in range(2):
                    self.assertEqual(evaluate(words[1+b], old, v), evaluate(mask, b, v))

    def test_spacing(self):
        self.assertEqual(len(set(GAPS.values())), 4)
        for (b, r), interval in GAPS.items():
            self.assertEqual(interval, SLOT*(1+b)+ALERT[r]-ALERT[b])
            self.assertEqual(ALERT[r]+LEAD[r], SLOT*r+DUE[r])
            t = 329447
            self.assertEqual(join(t, t+interval),
                             ((t+LEAD[b], PORT[b]), (t+interval+LEAD[r], PORT[r])))

    def test_invalid(self):
        for key in (-1, 16, True):
            with self.assertRaises(ValueError):
                dispatch(key)
        with self.assertRaises(ValueError):
            join(500, 600)
        with self.assertRaises(ValueError):
            board("11")
        with self.assertRaises(ValueError):
            board("10", ())

    @unittest.skipUnless(os.environ.get("TRACK_JUMP_FULL"), "raw Penta and eastern interventions")
    def test_two_independent_inputs(self):
        a = board("10")
        b = board("01")
        c = board("10", aux=1)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-5724], b.data[:-5724])
        self.assertEqual(a.data[-5695:], b.data[-5695:])
        self.assertEqual(a.data[:-1], c.data[:-1])
        self.assertEqual((a.data[-1], c.data[-1]), ("0", "1"))
        self.assertEqual(a.start+len(a.data)-1, 5696)

        for raw, flip, aux in itertools.product(("10", "01"), range(2), range(2)):
            item = replay(raw, flip=flip, aux=aux)
            b = int(raw[1]) ^ flip
            v = 1-aux
            z = b ^ v
            self.assertEqual(item.contacts[0], (TICK, PORT[1], 0, b, b))
            self.assertEqual(item.contacts[1], ((53011, 98903)[b], PORT[b], b+1, v, z))
            self.assertEqual(item.contacts[2][1:3], (PORT[z], b+z+2))
            self.assertEqual(item.hits[0], (42146, 55716)[b])
            self.assertEqual(item.hits[1]-item.hits[0], GAPS[b, z])
            self.assertEqual(item.through, 268503)

    @unittest.skipUnless(os.environ.get("TRACK_JUMP_FULL"), "live second-question edits")
    def test_second_cell(self):
        for raw, b in (("10", 0), ("01", 1)):
            item = replay(raw, edits=(((53011, 98903)[b], PORT[b]),))
            self.assertEqual(item.contacts[1][-2:], (0, b))
            self.assertEqual(item.hits[1]-item.hits[0], GAPS[b, b])


if __name__ == "__main__":
    unittest.main()
