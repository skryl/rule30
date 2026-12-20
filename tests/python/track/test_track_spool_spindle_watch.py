"""A resident XOR after live arrivals, through independent full eight-rule source pops."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as s
from research.track.spool import spindle_duet as d
from research.track.spool import spindle_reel as r
from research.track.spool import spindle_watch as w
from tests.python.track.test_track_spool_spindle_burst import source
from tests.python.track.test_track_spool_spindle_reel import successor


class Watch(unittest.TestCase):
    def compare(self, drive, payload, k, resident=None, gates=None, edit=None, backend="auto"):
        _, trace = w.replay(drive, payload, k, backend, resident=resident, gates=gates, edit=edit)
        resident, gates = w.commands(drive, k, resident, gates)
        self.assertEqual(trace.drive, list(map(d.byte, drive)))
        self.assertEqual(trace.marker, drive)
        self.assertEqual(trace.visits, [[d.byte(int(a) ^ (j % 2)) for a in resident]
                                       for j in range(w.turns(k)+1)])
        values = [int(b) ^ int(i == edit) for i, b in enumerate(drive)]
        expected = [[str(v)+"001" for v in values]]
        for group in zip(*gates):
            values = [(int(op) >> value) & 1 for op, value in zip(group, values)]
            expected.append([str(v)+"001" for v in values])
        self.assertEqual(trace.gates, expected)
        self.assertEqual(trace.arrival, expected[-1])
        word = "".join(str(v ^ int(a) ^ (k % 2)) for v, a in zip(values, resident))
        epochs = list(source(word, payload))
        epochs.append(successor(*epochs[-1]))
        self.assertEqual(list(r.epochs(payload, s.depth(len(word)), trace.rows)), epochs)
        return trace

    def test_scalar(self):
        self.compare("1", "01", 0, resident="1", gates=("122",), backend="python")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_generated_marker(self):
        for k in (0, 1, 5):
            original = self.compare("00000", "101", k)
            changed = self.compare("00000", "101", k, edit=2)
            self.assertEqual(changed.visits, original.visits)
            self.assertEqual(changed.marker, original.marker)
            self.assertEqual(list(r.epochs("101", 1, original.rows))[-2], (0, s.letters("0")))
            self.assertEqual(list(r.epochs("101", 1, changed.rows))[-2], (0, s.letters("101")))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_all_gates(self):
        for k, edit in itertools.product((0, 2), (None, 0, 3)):
            ops = ["2"*(w.length(k)-1)+str(j) for j in range(4)]
            for v in ("0011", "1100"):
                self.compare(v, "01", k, resident="0110", gates=ops, edit=edit)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_mixed(self):
        for drive, resident in (("011001011", "100001111"), ("1010010010", "1100101000")):
            ops = [("1203"*2)[i % 2:7+i % 2] for i in range(len(drive))]
            for payload in ("", "000", "1010011"):
                self.compare(drive, payload, 1)
                self.compare(drive, payload, 1, resident, ops, 2)

    def test_independence(self):
        for k in (0, 1):
            word, payload = "00000", "101"
            base = w.layout(word, payload, k)
            gates = ["2"*w.length(k)]*len(word)
            for i in (0, 2, 4):
                j = w.pos(payload, 1, k, i)+w.width(k)
                alt = w.layout(word[:i]+"1"+word[i+1:], payload, k)
                self.assertEqual([p+base.start for p, (a, b) in enumerate(zip(base.data, alt.data))
                                  if a != b], [j+6, j+7])
                for g in (0, w.length(k)-1):
                    ops = gates.copy()
                    ops[i] = ops[i][:g]+"1"+ops[i][g+1:]
                    mixed = w.layout(word, payload, k, gates=ops)
                    diffs = [j-549-(p+base.start)
                             for p, (a, b) in enumerate(zip(base.data, mixed.data)) if a != b]
                    self.assertTrue(diffs)
                    self.assertTrue(all(456*g < v <= 456*(g+1) for v in diffs))

    def test_bad(self):
        for args in (("", 1), ("11", -1), ("10", 1, "0"), ("1", 0, "1", ["1122"])):
            with self.assertRaises(ValueError):
                w.commands(*args)
        with self.assertRaises(ValueError):
            w.replay("1", "10", edit=1)
