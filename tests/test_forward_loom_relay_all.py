import unittest

from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.relay_all import forward_loom_relay_all as source
from research.forward_loom.switch.forward_loom_switch import build, evaluate
from research.general.rule30.rule30 import words


class RelayAllTest(unittest.TestCase):
    def test_all_short_sources(self):
        for w in words(10):
            ops = build(source.commands(w))
            self.assertEqual(len(ops), 4*(len(w)+1))
            self.assertEqual(evaluate(ops, 0 if w.startswith("1") else 2) == 0,
                             source.reference(w))
            if w.startswith("1"):
                mate = source.mate(w)
                self.assertEqual(source.commands(w), source.commands(mate))
                self.assertEqual(evaluate(ops, 2) == 0, source.reference(mate))

    def test_original_family(self):
        for m in range(12):
            a, b = relay.tape(m, 1), relay.tape(m, 0)
            self.assertEqual(source.mate(a), b)
            self.assertEqual(source.level(a), m)
            self.assertEqual(source.level(b), m)
            self.assertEqual(source.commands(a), source.commands(b))
            self.assertEqual((source.reference(a), source.reference(b)), (True, False))

    def test_passive_projection(self):
        for m in (0, 1):
            for b in (0, 1):
                self.assertEqual(source.projection(m, b), 3*(m+1)+1)

    def test_relay_alias_resolved(self):
        self.assertEqual(relay.encode("0101"), relay.encode("0011"))
        for w, answer in (("0101", True), ("0011", False)):
            self.assertEqual(source.replay(w, full=False)[1][-1] == 0, answer)

    def test_register(self):
        for w in ("", "100", "1010", "00101", "10000001", "0001101"):
            self.assertEqual(source.replay(w, full=False)[1][-1] == 0, source.reference(w))
            if w.startswith("1"):
                self.assertEqual(source.replay(w, edit=True, full=False)[1],
                                 source.replay(source.mate(w), full=False)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source.commands("abc")
        with self.assertRaises(ValueError):
            source.mate("010")
