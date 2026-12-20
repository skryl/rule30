"""Independent scalar checks of normalized units and the two-input test."""
from itertools import product
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_fold as fold


def grow(w, s, n):
    return "".join(fold.shifted(w, i*s) for i in range(n))


def tiny(width, budget):
    states = profiles = matches = 0
    for length in range(width+1):
        for word in product("01234", repeat=length):
            v = "".join(word)
            for q in range(5):
                states += 1
                p, row = q, v
                for _ in range(budget):
                    p, row = fold.sweep(p, row)
                    if not row.startswith(v):
                        continue
                    extra = row[length:]
                    for size in range(1, len(extra)+1):
                        if len(extra) % size:
                            continue
                        w = extra[:size]
                        d = len(extra)//size
                        for s in range(1, 5):
                            if (q+s*d) % 5 != p or grow(w, s, d) != extra:
                                continue
                            profiles += 1
                            x, y = q, v+grow(w, s, 5)
                            for _ in range(budget):
                                x, y = fold.sweep(x, y)
                                total, rest = divmod(len(y)-length, size)
                                if rest or total <= d or (q+total*s) % 5 != x:
                                    continue
                                matches += y == v + grow(w, s, total)
        yield f"width {length} states {states} profiles {profiles} matches {matches}"


class TestOffset(TestCase):
    def test_profiles(self):
        for p, c, u in product(range(5), ("", "120344", "333", "24"),
                               ("0", "300000", "334", "343411")):
            q, v = fold.sweep(p, c)
            s, _ = fold.sweep(0, u)
            _, w = fold.sweep(q, u)
            for n in range(9):
                self.assertEqual(fold.sweep(p, c+u*n), ((q+n*s) % 5, v+grow(w, s, n)))

    @skipUnless(which("g++"), "requires C++17")
    def test_native(self):
        src = Path(fold.__file__).with_name("rebase_offset.cpp")
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / "offset"
            run(["g++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
            result = run([str(exe), "3", "8"], check=True, text=True, capture_output=True)
            self.assertEqual(result.stdout.splitlines(), list(tiny(3, 8)))
            larger = run([str(exe), "5", "87"], check=True, text=True, capture_output=True)
            self.assertEqual(larger.stdout.splitlines()[-1],
                             "width 5 states 19530 profiles 385 matches 0")
