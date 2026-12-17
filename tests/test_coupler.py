from pathlib import Path
import unittest

from research.coupler.overview.coupler import install, replay, stages


class TestCoupler(unittest.TestCase):
    def test_one_bit(self):
        a, b = [install(3, bit, "1001") for bit in (0, 1)]
        self.assertEqual(a.start, 124)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertEqual(a.data[-1]+b.data[-1], "01")

    def test_certificates(self):
        source = Path(__file__).resolve().parents[1] / "Rule30" / "CouplerPlate.lean"
        text = source.read_text(encoding="utf-8")
        for bit, name, count in [(0, "lowerBit", 72), (1, "upperBit", 42)]:
            path = [f"⟨{w},0x{fixed:x},[{','.join(map(str, free))}]⟩"
                    for w, fixed, free in stages(bit)]
            self.assertEqual(len(path), count+1)
            self.assertIn(f"def {name} : Stage := {path[0]}", text)
            self.assertIn(f"def {name}Path : List Stage :=\n  [" +
                          ",\n   ".join(path[1:])+"]", text)

    def test_replay(self):
        for links in range(4):
            for tail in ("0", "1", "01", "100110110100"):
                for bit in (0, 1):
                    with self.subTest(links=links, tail=tail, bit=bit):
                        expected = (None, None) if bit else (72+129*links, 73+129*links)
                        self.assertEqual(replay(links, bit, tail)[1:], expected)

    def test_reference(self):
        self.assertEqual(replay(1, 0, "110", "python")[1:], (201, 202))
        self.assertEqual(replay(1, 1, "110", "python")[1:], (None, None))
