import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from research.two.expand_signal import two_expand_signal as sig
from research.two.expand_signal_record import two_expand_signal_record as rec
from research.double.live_grid.double_live_grid import Instruction, State


class PulseRecord(unittest.TestCase):
    def test_replays(self):
        pairs = [("incX", 0, 0), ("incY", 1, 0), ("decX", 0, 1), ("decX", 1, 0),
                 ("decY", 0, 0), ("decY", 0, 1), ("halt", 0, 0)]
        for kind, x, y in pairs:
            program = (Instruction(kind, 1, 2), Instruction("halt"), Instruction("halt"))
            state = State(0, x, y)
            with patch.object(State, "step", side_effect=AssertionError):
                with patch.object(rec, "decode", side_effect=AssertionError):
                    strip = rec.install(program, state)
                    hits, bit = rec.replay(strip.commands())
            self.assertEqual(rec.compressed(strip), (hits, bit))
            self.assertEqual(len(hits), 1)
            self.assertEqual(rec.read(3, hits[0]), (state.step(program), int(kind.startswith("dec"))))
            self.assertEqual(bool(bit), kind == "decX" and x > 0 or kind == "decY" and y > 0)
            self.assertEqual(hits[0], 177 * 179 * (strip.first if bit else strip.last))

    def test_large_separate_exponents(self):
        for kind in ("incX", "incY", "decX", "decY", "halt"):
            program = (Instruction(kind, 2, 1), Instruction("halt"), Instruction("halt"))
            for x, y in ((400, 700), (0, 700), (400, 0)):
                state = State(0, x, y)
                strip = rec.install(program, state, 133)
                hits, bit = rec.compressed(strip)
                self.assertEqual(len(hits), 1)
                self.assertEqual(rec.read(3, hits[0]), (state.step(program), 133 + int(kind.startswith("dec"))))
                self.assertEqual(bool(bit), bool(kind == "decX" and x or kind == "decY" and y))

    def test_same_exit_and_reverse_order(self):
        for yes in (1, 2):
            program = (Instruction("halt"), Instruction("halt"), Instruction("decX", yes, 1))
            state = State(2, 0, 0)
            strip = rec.install(program, state, 1)
            hits, bit = rec.replay(strip.commands())
            self.assertEqual(bit, 0)
            self.assertEqual(rec.read(3, hits[0]), (State(1, 0, 0), 2))

    def test_actual_handoff(self):
        for kind, n in (("even", 1), ("triple", 3)):
            code = sig.program(kind, n)
            for edit in (None, code.index("H") - (2 if kind == "even" else 3)):
                self.assertEqual(rec.replay(code, edit)[0], sig.segmented(code, edit))
            for suffix in ("HFFH", "HFHS", "HSFHFH"):
                self.assertEqual(rec.replay(code + suffix)[0], sig.segmented(code + suffix))

    @unittest.skipUnless(shutil.which("g++"), "requires C++17")
    def test_raw_cones(self):
        with tempfile.TemporaryDirectory() as folder:
            binary = Path(folder) / "expand_replay"
            source = Path(__file__).resolve().parents[2] / "native" / "expand_replay.cpp"
            subprocess.run(["g++", "-O2", "-std=c++17", str(source), "-o", str(binary)], check=True)
            for code in ("", "F", "SFSFHFSFFH", "SFHFFH", "SH" * 13 + "FH"):
                data = subprocess.check_output([binary], input=code, text=True)
                self.assertEqual(list(map(int, data.split())), sig.raw(code))
            data = subprocess.check_output([binary, "177"], input="SFHFFH", text=True)
            self.assertEqual(list(map(int, data.split())), sig.segmented("SFHFFH", 1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            rec.record(1, 1, Instruction("incY"), 2)
        with self.assertRaises(ValueError):
            rec.read(1, 13)
        with self.assertRaises(ValueError):
            rec.read(2, sig.SCALE * 15)


if __name__ == "__main__":
    unittest.main()
