import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, words
from research.track.fugue.track_fugue import (
    BLOCK, CYCLE, GROUP, ORDER, PROGRAM, SLOT, SOCKET, START, TARGET, TILES, WRITE,
    X, Y, contacts, install, layout, letters, member, replay, reports, source, wave,
)
from research.track.signal.track_signal import encode, table


class FugueTests(unittest.TestCase):
    def test_templates(self):
        path = REPO_ROOT / "Rule30" / "TrackFugueMedium.lean"
        expected = tuple(int(v, 16) for v in re.findall(r"0x[0-9a-f]+", path.read_text()))
        raw = tuple(int(wave(b, t)[::-1], 2) for b in ("1", "0", "end") for t in range(12))
        self.assertEqual(raw, expected)
        for a, b, t in product(BLOCK, BLOCK, range(12)):
            raw = tuple(map(int, wave(a, t)+wave(b, t)))
            out = "".join(str(x ^ (y | z)) for x, y, z in zip(raw[:SLOT], raw[1:], raw[2:]))
            self.assertEqual(out, wave(a, t+1))

    def test_disjoint(self):
        self.assertEqual(ORDER, (0, 4, 6, 2, 1, 5, 3, 7))
        for sites, n in ((X, 8), (Y, 28)):
            self.assertTrue(all(len(slot) == n for slot in sites))
            offsets = set().union(*sites)
            self.assertEqual(len(offsets), 8*n)
            self.assertLess(max(offsets), 1816)
        self.assertEqual((X[0][:2], Y[0][10]), ((375, 159), 159))
        self.assertEqual((START, len(TARGET), TARGET[-30:]),
                         (1113, 219, "100001000111000000010001110001"))

    def test_literal_slots(self):
        for z in words(8):
            row = install(z)
            self.assertEqual(len(row.data), SLOT*len(z))
            self.assertEqual(row.left, BLOCK["0"][::-1])
            self.assertEqual(row.right, BLOCK["end"])
            for i, bit in enumerate(z):
                pos = SOCKET[i] if len(z) == 8 else i
                self.assertEqual(row[SLOT*pos+159], int(bit))
        self.assertEqual(layout("1111000011"), "1001101011")
        self.assertEqual(install(TILES[1]).data[:SLOT], install("1").data)

    def test_phases(self):
        self.assertEqual(PROGRAM, Program(table("101")))
        for bit in "01":
            z = letters(bit)
            states = tuple(source(z, 3))
            self.assertEqual([n for n, _, _ in states], [0, 64, 224, 288, 448, 512, 672])
            self.assertTrue(all(p == 4 for _, p, _ in states))
            self.assertEqual(states[2][2], encode(TILES[1-int(bit)]))
            self.assertEqual(states[0][2], states[4][2])
            entry = encode("0".join(z))
            for phase, tape in PROGRAM.states(entry, len(entry)):
                pass
            for phase, tape in PROGRAM.states(tape, len(tape), phase=phase):
                pass
            self.assertEqual((phase, tape), (4, encode(z)))

    def test_live(self):
        for w in words(3):
            if not w:
                continue
            out = replay(letters(w), rounds=3, backend="python")
            self.assertFalse(out.alarms)
            self.assertEqual(len(out.records), 7)
            self.assertEqual([n for _, n, _, _ in out.records],
                             [len(w)*i for i in (0, 64, 224, 288, 448, 512, 672)])
            self.assertEqual(out.records[-1][-1],
                             encode(letters(w.translate(str.maketrans("01", "10")))))

    def test_control(self):
        out = replay("1", backend="python")
        self.assertEqual(out.alarms, (CYCLE,))
        self.assertEqual([(t, n, p, len(w)) for t, n, p, w in out.records],
                         [(0, 0, 4, 8), (145, 8, 4, 28), (954, 36, 0, 0)])
        row = install("1")
        self.assertEqual(reports(row, 3*CYCLE, "python"), (CYCLE,))
        for flip in ((0, 159), (WRITE, WRITE+159), (CYCLE-1, START-1)):
            self.assertFalse(reports(row, CYCLE, "python", flip=flip))
            _, (bits,) = sample(row, [(CYCLE, START, len(TARGET))], "python", flip=flip)
            self.assertNotEqual(bits[0], TARGET[0])
            self.assertEqual(bits[1:], TARGET[1:])

    def test_every_contact(self):
        for k, group in product(range(2), range(2)):
            result = contacts(letters("01"), k, group, "python")
            live = [r for r in result if r.child is not None]
            self.assertEqual(len(result), 16)
            self.assertEqual(len({r.y for r in result}), 16)
            self.assertEqual(len({r.x for r in result}), 8)
            self.assertEqual([r.child for r in live], list(range(8)))
            self.assertEqual([r.owner for r in live], [1, 1, 1, 3, 3, 3, 5, 7]
                             if group == k else [1, 3, 3, 3, 5, 5, 5, 7])
            for r in live:
                self.assertTrue(r.changed)
                allowed = {CYCLE*(k+1)+GROUP*group+i for i in X[r.child][:2]}
                self.assertTrue(set(r.changed) <= allowed)
        self.assertEqual(contacts(TILES[0], backend="python")[1].changed, (1329,))

    def test_scope(self):
        for z in ("", "0", "11", "x", "01010101"):
            self.assertFalse(member(z))
            with self.assertRaises(ValueError):
                replay(z)
        with self.assertRaises(ValueError):
            contacts("1")
        self.assertEqual(tuple(source("00000000", 4))[-1], (300, 0, ""))
        self.assertFalse(reports(install("00000000"), 4*CYCLE, "python"))
        # A single literal substitution changes the corresponding complete
        # translated block, with no change outside it on this ordinary run.
        z = TILES[0]
        zz = z[:1]+"0"+z[2:]
        windows = [(t, t, GROUP) for t in (0, 145, 954)]
        _, old = sample(install(z), windows, "python")
        _, new = sample(install(zz), windows, "python")
        for a, b in zip(old, new):
            change = {j//SLOT for j in range(GROUP) if a[j] != b[j]}
            self.assertEqual(change, {SOCKET[1]})

    @unittest.skipUnless(EXE.is_file(), "optional orbit_fast binary")
    def test_fast_parity(self):
        z = letters("011")
        self.assertEqual(replay(z).records, replay(z, backend="python").records)
        self.assertEqual(contacts(z, 2, 1), contacts(z, 2, 1, "python"))


if __name__ == "__main__":
    unittest.main()
