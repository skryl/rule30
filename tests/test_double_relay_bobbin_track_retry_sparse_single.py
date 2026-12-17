import unittest
from itertools import product
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, body
from research.double_relay_bobbin_track.retry_sparse.double_relay_bobbin_track_retry_sparse import Reader as FullReader
from research.double_relay_bobbin_track.retry_sparse_single.double_relay_bobbin_track_retry_sparse_single import Reader, address, replay
from research.general.rule30.rule30 import Program


class SingleStationTests(unittest.TestCase):
    def trial(self, p, w, count, site=0):
        row = encode(p, w)
        tapes = [t for _, t in p.states(w, count)]
        with patch.object(Program, "states", side_effect=AssertionError):
            observed = replay(p, row, count, site=site)
        copy = FullReader(p, site)
        for i, event in enumerate(observed):
            old = copy.push(event.bits)
            self.assertEqual((old.answer, old.ticks), (event.answer, event.ticks))
            tape = tapes[i] if i < len(tapes) else ""
            self.assertEqual(event.answer, tape[:1] or None)
            self.assertEqual(address(event.register), (i, i > len(w)))
            scale = 8**i
            self.assertEqual(event.register % scale, scale-1-body(w[:i]))
            self.assertEqual(event.register // scale, body(tape[max(len(w)-i, 0):]))
            if i >= len(w):
                self.assertEqual(event.register*copy.q.P, old.nominal)
            self.assertLessEqual(scale, 7*event.register+1)
            self.assertLessEqual(event.register.bit_length(), 3*i*(1+max(map(len, p.rules))))
            # A fresh reader needs only this integer from the snapshot.
            resumed = Reader(p, site)
            resumed.value = event.register
            self.assertEqual(resumed.dates(), event.ticks)
            self.assertEqual(resumed.push(event.bits), event.answer)
            if i+1 < count:
                self.assertEqual(resumed.value, observed[i+1].register)
        return observed

    def test_both_sides_of_unknown_boundary(self):
        for rule in ("", "0", "1"):
            for m in range(3):
                for chars in product("01", repeat=m):
                    self.trial(Program((rule,)), "".join(chars), 3, site=3)
        self.trial(Program(("", "1")), "01", 3)
        self.trial(Program(("",)*8), "", 2)

    def test_single_station(self):
        events = self.trial(Program(("0",)), "1", 4)
        data = [(format(t.register, "o"), t.ticks, t.bits, t.answer) for t in events]
        self.assertEqual(data, [("0", (16, 24), "11", "1"),
                                ("41", (27, 29), "00", "0"),
                                ("71", (36, 37), "00", None),
                                ("771", (41, 43), "01", None)])

    def test_upstream_causality(self):
        for rule, site, change, before, after in (
                ("0", 16000, (15936, 15899), None, "0"),
                ("1", 32768, (32320, 32290), "1", None)):
            p = Program((rule,))
            base = self.trial(p, "1", 3, site)
            x = encode(p, "1")
            edited = replay(p, x, 3, site=site, flip=change)
            self.assertEqual(edited[:-1], base[:-1])
            self.assertEqual(edited[-1].register, base[-1].register)
            self.assertEqual((base[-1].answer, edited[-1].answer), (before, after))
            self.assertEqual(edited, replay(p, x, 3, site=site, flip=change,
                                            full=True, backend="python"))

    def test_noninputs(self):
        with self.assertRaises(ValueError):
            address(-1)
        with self.assertRaises(ValueError):
            Reader(Program(("0",)), -1)
        for sample in ("", "0", "10x", "xx"):
            with self.assertRaises(ValueError):
                Reader(Program(("0",))).push(sample)


if __name__ == "__main__":
    unittest.main()
