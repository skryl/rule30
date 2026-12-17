"""One permanently fixed column and two predetermined ticks per command."""
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_sparse.double_relay_bobbin_track_retry_sparse import Reader, cursor, emission, far, nominal, replay
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.rule30.rule30 import Program


class Sparse(TestCase):
    def trial(self, p, w, count, site=0):
        x = encode(p, w)
        rules = Board(0, header(p))
        nominal = list(p.states(w, count))
        with patch.object(Program, 'states', side_effect=AssertionError):
            records = replay(p, x, count, site=site)
        t = -1
        copy = Reader(p, site)
        for i, v in enumerate(records):
            expected = nominal[i][1] if i < len(nominal) else ""
            self.assertEqual(v.answer, expected[:1] or None)
            self.assertEqual(v, copy.push(v.bits))
            self.assertEqual(len(v.bits), 2)
            self.assertEqual(v.width, len(w) if len(w) <= i else None)
            self.assertEqual(v.prior is not None, len(w) == i)
            self.assertGreater(v.ticks[0], t)
            self.assertLess(v.ticks[0], v.ticks[1])
            t = v.ticks[1]
            self.assertGreater(v.phase, 1 << (3*i))
            self.assertLessEqual(v.phase, 9 << (3*i))
            if i >= len(w):
                self.assertEqual(v.nominal, rules.P*(launch(3*i, expected)-launch(0, w)))
        return records

    def test_advised(self):
        p = Program(("0",))
        got = self.trial(p, "1", 3, 7)
        samples = {t: b for r in got for t, b in zip(r.ticks, r.bits)}
        for n, expected in enumerate([(0, 3), (2112, 6), (3648, 6), (32320, 9)]):
            self.assertEqual(cursor(p, 7, 1, n, samples.__getitem__), expected)
            self.assertEqual(nominal(p, 7, 1, n, lambda t: samples[t] == "1"), expected[0])

    def test_unknown_width(self):
        for rules in (("",), ("0",), ("1",)):
            p = Program(rules)
            for width in range(3):
                for bits in product("01", repeat=width):
                    v = self.trial(p, "".join(bits), 3)
                    self.assertEqual([r.ticks for r in v], [Reader(p).dates(n) for n in range(3)])

    def test_generated_shift(self):
        p = Program(("0",))
        visits = self.trial(p, "1", 3)
        self.assertEqual([v.ticks for v in visits], [(16, 24), (27, 29), (36, 37)])
        self.assertEqual([v.answer for v in visits], ["1", "0", None])
        self.assertEqual((visits[1].bits, visits[1].prior, visits[1].clock), ("00", "00", "01"))
        self.assertEqual([v.nominal for v in visits], [None, 2112, 3648])
        with self.assertRaises(ValueError):
            emission(p, visits[-1], late=True)

    def test_multiple_payloads(self):
        p = Program(("", "1"))
        visits = self.trial(p, "01", 3, site=3)
        self.assertEqual([v.answer for v in visits], ["0", "1", "1"])
        repeated = self.trial(Program(("1",)), "11", 4)
        self.assertEqual([v.answer for v in repeated], ["1"]*4)
        self.assertGreater(repeated[-1].nominal, repeated[-1].ticks[1])

    def test_eight(self):
        visits = self.trial(Program(("",)*8), "", 2)
        self.assertEqual([v.answer for v in visits], [None, None])

    def test_emission_interventions(self):
        # One upstream edit, after the actual Queue write. The first possible
        # column difference is the selected sparse sample.
        for rule, site, late, coord, orig, new, bit in (
                ("0", 16000, True, (15936, 15899), None, "0", "1"),
                ("1", 32768, False, (32320, 32290), "1", None, "0")):
            p = Program((rule,))
            plain = self.trial(p, "1", 3, site)
            flip = emission(p, plain[-1], late=late)
            self.assertEqual(flip, coord)
            x = encode(p, "1")
            self.assertEqual(moving(x, [(*flip, 1)], None), [bit])
            changed = replay(p, x, 3, site=site, flip=flip)
            self.assertEqual(changed[:-1], plain[:-1])
            self.assertEqual((plain[-1].answer, changed[-1].answer), (orig, new))
            self.assertEqual(changed, replay(p, x, 3, site=site, flip=flip,
                                             full=True, backend="python"))
            self.assertEqual(plain, replay(p, x, 3, site=site,
                                           full=True, backend="python"))

    def test_uniform_delay(self):
        p = Program(("",))
        site = far(p, 1, 2)
        for w in ("", "0", "1"):
            v = self.trial(p, w, 3, site)
            self.assertLess(emission(p, v[-1], late=True)[0], v[-1].ticks[0])

    def test_preconditions(self):
        p = Program(("",))
        with self.assertRaises(ValueError):
            Reader(p, -1)
        for bits in ("", "1", "010", "xx"):
            with self.assertRaises(ValueError):
                Reader(p).push(bits)
