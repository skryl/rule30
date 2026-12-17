from research import REPO_ROOT
from pathlib import Path
import re
import unittest

from research.motor.loop import motor_loop
from research.motor.program import motor_program as m
from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer_signal.quick_library_steer_signal import first


class MotorProgram(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(m.discover(), m.PROGRAMS)
        self.assertEqual(len(set(m.PROGRAMS)), 256)
        self.assertEqual(max(m.PROGRAMS), 7571)
        self.assertEqual(m.program(0x96), 0x12D9)
        self.assertEqual(m.program(0xCA), 0x56D)

    def test_kernel_table(self):
        path = REPO_ROOT / "Rule30" / "MotorProgramData.lean"
        planes = re.findall(r"0x([0-9a-f]{64})", path.read_text(encoding="utf8"))
        self.assertEqual(len(planes), 13)
        for i, plane in enumerate(planes):
            column = sum(((p >> i) & 1) << mask for mask, p in enumerate(m.PROGRAMS))
            self.assertEqual(int(plane, 16), column)

    def test_independent_fields(self):
        for mask in range(256):
            for j in range(8):
                x = m.payload(mask, j, 12345)
                self.assertEqual((x >> 148) & 8191, m.program(mask))
                self.assertEqual((x >> 162) & 7, j)
                self.assertEqual(x >> 737, 12345)
                self.assertEqual(x ^ m.payload(mask, 0, 12345), j << 162)
                self.assertEqual(x ^ m.payload(0, j, 12345),
                                 (m.program(mask) ^ m.program(0)) << 148)

    def test_invalid(self):
        for args in ((-1, 0), (256, 0), (0, -1), (0, 8), (0, 0, -1)):
            with self.assertRaises(ValueError):
                m.payload(*args)
        with self.assertRaises(ValueError):
            m.replay(0, 0, edit=(396, 163))
        for args in ((-1, 0), (8, 0), (0, -1)):
            with self.assertRaises(ValueError):
                m.raw(*args)
        with self.assertRaises(ValueError):
            m.closed(7, 0)
        with self.assertRaises(ValueError):
            m.controlled(0, 0, 2, edit=m.GATE)

    def test_every_truth_table(self):
        for mask in range(256):
            for j in range(8):
                b = (mask >> j) & 1
                result = m.replay(mask, j)
                self.assertEqual(result.stored, b)
                self.assertEqual(result.resets, 18)
                self.assertEqual(result.turn_tick, 550 if b else None)
                self.assertEqual(result.signal_tick, 847 if b else None)

    def test_diagnostic(self):
        for mask in range(256):
            for j in range(8):
                result = m.replay(mask, j, edit=m.OUTPUT)
                self.assertEqual(result.stored, (mask >> j) & 1)
                self.assertIsNone(result.signal_tick)
                self.assertIsNone(result.turn_tick)

    def test_independent_reference_and_free_suffix(self):
        column = [(t, 0, 1) for t in range(900)]
        for mask, j in ((0, 1), (255, 4), (0x96, 3), (0xCA, 6)):
            for edit in (None, m.OUTPUT):
                suffix = (1 << 513) + 123
                result = m.replay(mask, j, suffix, edit=edit)
                seed = motor.seed(motor_loop.load(m.payload(mask, j, suffix)))
                _, trace = orbits.sample(seed, column, "python", flip=edit)
                self.assertEqual(first("".join(trace)), result.signal_tick)

    def test_recoverable(self):
        x = m.payload(0xCA, 5, 123)
        y = x
        for _ in range(18):
            self.assertTrue(motor_loop.enabled(y))
            y = motor_loop.payload(y)
        self.assertFalse(motor_loop.enabled(y))
        self.assertEqual(y.bit_length(), x.bit_length() + 360)
        for _ in range(18):
            y = motor_loop.previous(y)
        self.assertEqual(y, x)

    def test_guarded_lookup(self):
        for mask in (0, 255, 0x96, 0xCA):
            for j in range(8):
                x = m.payload(mask, j, 123)
                for r, n in enumerate((10, 5, 3, 4, 7, 6, 3, 18)):
                    y = m.raw(r, x >> 148)
                    self.assertEqual(x ^ y, (3 ^ (r & 3)) + ((1 ^ (r >> 2)) << 28))
                    result = m.controlled(mask, j, r, 123)
                    self.assertEqual(result.nand, int(r != 7))
                    self.assertEqual(result.resets, n)
                    self.assertEqual(result.signal_tick,
                                     847 if r == 7 and (mask >> j) & 1 else None)
                blocked = m.controlled(mask, j, 7, 123, edit=m.GATE)
                self.assertEqual(blocked.resets, 4)
                self.assertIsNone(blocked.signal_tick)

    def test_free_upper_word(self):
        for q in (0, 1, (1 << 613)-1, (1 << 700) + 0xBEEF):
            for r in range(8):
                x = m.raw(r, q)
                self.assertEqual(x >> 148, q)
                for _ in range((10, 5, 3, 4, 7, 6, 3, 12)[r]):
                    self.assertTrue(motor_loop.enabled(x))
                    x = motor_loop.payload(x)
                if r != 7:
                    self.assertFalse(motor_loop.enabled(x))
                edit = m.GATE if r == 7 else None
                self.assertIsNone(m.closed(r, q, edit=edit).signal_tick)

    def test_guard_reference(self):
        probes = [(t, 0, 1) for t in range(900)]
        probes.insert(23, (22, 128, 1))
        for r, edit in ((0, None), (6, None), (7, None), (7, m.GATE)):
            x = m.raw(r, m.payload(255, 1, 3) >> 148)
            seed = motor.seed(motor_loop.load(x))
            _, trace = orbits.sample(seed, probes, "python", flip=edit)
            self.assertEqual(trace.pop(23), str(int(r != 7)))
            self.assertEqual(first("".join(trace)), 847 if r == 7 and not edit else None)


class Cascade(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(m.discover_cascade(), m.CASCADE_PROGRAMS)
        path = REPO_ROOT / "Rule30" / "MotorProgramCascadeData.lean"
        table = path.read_text(encoding="utf8").split("def code (m : Table) :=")[1]
        codes = table.split("[", 1)[1].split("]", 1)[0]
        self.assertEqual(tuple(map(int, codes.split(","))), m.CASCADE_PROGRAMS)

    def test_independent_inputs_and_edit(self):
        for mask, p in enumerate(m.CASCADE_PROGRAMS):
            self.assertEqual(p & ((1 << 8) | (1 << 16) | (1 << 19)), 0)
            for j in range(4):
                for c in range(2):
                    x = m.cascade_payload(mask, j, c, 0xFB)
                    self.assertEqual(x >> 737, 0xFB)
                    self.assertEqual((x >> 148) & ((1 << 25)-1),
                                     p | (c << 8) | ((j & 1) << 16) | ((j >> 1) << 19))
                    for edit in (None, m.INTERMEDIATE):
                        y = m.cascade(mask, j, c, 0xFB, edit=edit)
                        f = (mask >> j) & 1
                        r = f ^ int(edit is not None)
                        self.assertEqual((y.computed, y.retained, y.stored, y.complement),
                                         (f, r, r & c, 1-c))
                        self.assertEqual(y.resets, 18)
                        self.assertEqual(y.signal_tick, 847 if r & c else None)

    def test_guarded_cascade(self):
        for r in range(8):
            for j in range(4):
                for c in range(2):
                    y = m.cascade(6, j, c, control=r)
                    self.assertEqual(y.signal_tick, 847 if r == 7 and j in (1, 2) and c else None)

    def test_reference(self):
        timeline = [(t, 0, 1) for t in range(900)]
        probes = [(385, 155, 1), (396, 148, 1), (396, 164, 1), (396, 173, 1)]
        windows = sorted(timeline + probes)
        for mask, j, c in ((0, 3, 1), (6, 1, 0), (6, 2, 1), (7, 3, 1)):
            x = m.cascade_payload(mask, j, c, (1 << 541) + 99)
            seed = motor.seed(motor_loop.load(x))
            for edit in (None, m.INTERMEDIATE):
                _, values = orbits.sample(seed, windows, "python", flip=edit)
                obs = dict(zip(windows, values))
                f = (mask >> j) & 1
                r = f ^ int(edit is not None)
                self.assertEqual([int(obs[w]) for w in probes], [f, r, r & c, 1-c])
                self.assertEqual(first("".join(obs[w] for w in timeline)), 847 if r & c else None)

    def test_invalid(self):
        for args in ((16, 0, 0), (0, 4, 1), (0, 0, 2), (0, 0, 0, -1)):
            with self.assertRaises(ValueError):
                m.cascade_payload(*args)
        with self.assertRaises(ValueError):
            m.cascade(3, 0, 1, edit=m.OUTPUT)


if __name__ == "__main__":
    unittest.main()
