import re
import unittest
from pathlib import Path

from research.general.center.center_certificate import Prefixes


class CenterColumn(unittest.TestCase):
    def test_catalog(self):
        path = Path(__file__).resolve().parents[1] / "Rule30" / "CenterCatalog.lean"
        words = re.findall(r'⟨"([10]+)"', path.read_text())
        self.assertEqual(len(words), 50)
        classes = set()
        for word in words:
            rotations = {word[i:]+word[:i] for i in range(len(word))}
            self.assertEqual(len(rotations), len(word))
            classes.add(min(rotations))
        self.assertEqual(len(classes), len(words))

    def test_examples(self):
        self.assertIsNone(Prefixes(8).certificate("10"))
        self.assertEqual(Prefixes(5).certificate("11111110"), [(0, 1), (128, 0)])
        self.assertEqual(Prefixes(6).certificate("11000000"), [(252, 2), (248, 1), (252, 0)])
