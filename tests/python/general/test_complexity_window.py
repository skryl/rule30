import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, mock, skipUnless

from research.general.complexity import window as w


class WindowTest(TestCase):
    def test_displacements(self):
        values = {i*i+3*i+17: 7*i % 4096 for i in range(100)}
        h = w.hints(values)
        self.assertEqual({i: h.get(i) for i in values}, values)
        self.assertEqual(w.hints(dict(reversed(list(values.items())))), h)
        self.assertEqual(w.encode([2, 3, 1], 4), 0x132)

    def test_rank_direction(self):
        edges = {"01", "12", "22"}
        self.assertEqual(w.limits(edges), {})
        self.assertEqual(w.limits({q[::-1] for q in edges}), {"0": 0, "1": 1})
        self.assertEqual(w.limits({"01", "12"}), {"0": 2, "1": 1, "2": 0})

    def test_mismatch(self):
        data = ({4}, {3: 8}, {7}, {8: 2, 11: 3}, {17})
        sample = "\n".join(f"def {name} : {kt} :=\n  {table}"
                           for name, table, kt in zip(w.FIELDS, w.tables(data),
                                                      ["Keys", "Hint", "Keys", "Hint", "Keys"],
                                                      strict=True))
        with TemporaryDirectory() as tmp, mock.patch.object(w, "certificate", return_value=data):
            path = Path(tmp) / "Data.lean"
            path.write_text(sample)
            self.assertEqual(w.verify(path)["rank"], 2)
            path.write_text(sample.replace("0x4", "0x5", 1))
            with self.assertRaisesRegex(ValueError, "mismatch"):
                w.verify(path)

    @skipUnless(os.getenv("RULE30_WINDOW"), "set RULE30_WINDOW=1 to rebuild all five tables")
    def test_rebuild(self):
        self.assertEqual(w.verify(), dict(blocked=758, witness=42209, back=1969,
                                          rank=2517, front=168))
