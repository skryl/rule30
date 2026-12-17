import unittest

from research.compass_bell_seven_sound.rivet_ledger import compass_bell_aperture_seven_sound_rivet_ledger as ledger
from research.compass_bell_seven_sound.rivet_pin import compass_bell_aperture_seven_sound_rivet_pin as pin
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, words


class Ledger(unittest.TestCase):
    def test_source(self):
        for u in words(3):
            for v in words(3):
                a, b = u.count("1"), v.count("1")
                w = ledger.source(u, v)
                levels = list(ledger.stages(u, v))
                states = list(ledger.PROGRAM.states(w, levels[-1][0]))
                for i, p, q in levels:
                    self.assertEqual((p, q), states[i])
                self.assertEqual(levels[1][2], a*ledger.BEAD + ledger.GAP +
                                 b*ledger.BEAD + ledger.STOP)
                self.assertEqual(not levels[-1][2], a != b)
                w, k = ledger.inputs(u, v)
                self.assertEqual(w.count("1") - k, a - b)
                w, k = ledger.inputs(u, v, grid=True)
                self.assertEqual(len(w), (len(u) + len(v))**2)
                self.assertEqual(w.count("1") - k, (a - b)**2)

    def test_panel(self):
        for t in (0, 1, 17, 77):
            v, width = pin.panel(t)
            self.assertEqual(ledger.panel(t), f"{v:0{width}b}"[::-1])
            self.assertEqual(ledger.lower(t), ledger.lower(t, native=False))
        row = ledger.seed("", 0, 2)
        self.assertEqual(row.start + len(row.data), ledger.origin(0, 0, 2) + 234)
        self.assertEqual(ledger.alarms(row, 0, 0, 2), (None, None))

    def test_all_taps(self):
        # These moving probes use only the packet strip and its eastern continuation.
        for w in words(3):
            m, k = len(w), max(0, w.count("1") - 1)
            data = "".join(ledger.PACKETS[int(d)] for d in w[::-1])
            row = Row(data + ledger.HEADER, ledger.origin(m, k, 0))
            for edit in [None] + [i for i, d in enumerate(w) if d == "1"]:
                result = ledger.trace(row, m, k, clear=edit)
                self.assertEqual("".join(str(z.bit) for z in result.probes), w)
                num = w.count("1") - (edit is not None)
                self.assertEqual(result.departure, ledger.due(m, num))
                self.assertEqual(result.submission, int(k < num))
                for i, z in enumerate(result.probes):
                    self.assertEqual(z.tick, 683 + 714*i + 17*(
                        w[:i].count("1") - (edit is not None and edit < i)))

    @unittest.skipUnless(EXE.is_file() and ledger.PIN.is_file(), "native full cones")
    def test_fixed_alarms(self):
        for u, v, grid in [("1", "1", False), ("11", "1", False), ("0", "1", True)]:
            w, k = ledger.inputs(u, v, grid=grid)
            m = len(w)
            x = ledger.seed(w, k)
            t = ledger.due(m, k)
            arr = ledger.trace(x, m, k)
            for z in arr.probes:
                actual = sample(x, [(z.tick-1, z.site-2, 3), (z.tick, z.site, 1)])[1]
                self.assertEqual(actual, [f"1{1-z.bit}1", str(z.bit)])
                changed = sample(x, [(z.tick, z.site-2, 3)],
                                 flip=(z.tick-1, z.site-1))[1][0]
                ordinary = sample(x, [(z.tick, z.site-2, 3)])[1][0]
                self.assertEqual(changed, ordinary[:2] + str(1-z.bit))
            windows = [(z.tick, z.site, 1) for z in arr.probes]
            windows.append((t, pin.base(t, 0) + 34, 1))
            self.assertEqual("".join(sample(x, windows)[1]), w + str(arr.submission))
            f = pin.first(t, 0)
            hit = u.count("1") != v.count("1")
            self.assertEqual(ledger.alarms(x, m, k), (f, f+19) if hit else (None, None))
            if hit and not grid:
                for i, d in enumerate(w):
                    if d == "1":
                        flip = ledger.trace(x, m, k, clear=i).flip
                        self.assertEqual(ledger.alarms(x, m, k, flip=flip), (None, None))

    def test_errors(self):
        with self.assertRaises(ValueError):
            ledger.seed("001", 4)
        with self.assertRaises(ValueError):
            ledger.inputs("0", "2")
        with self.assertRaises(ValueError):
            ledger.trace(ledger.seed("", 0), 0, 0, clear=0)
