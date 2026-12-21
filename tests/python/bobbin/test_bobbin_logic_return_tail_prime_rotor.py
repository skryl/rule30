from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research import REPO_ROOT
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_rotor as rotor
from research.general.orbits.orbits import EXE


class RotorTest(TestCase):
    def test_lean_literals(self):
        source = (REPO_ROOT / "Rule30/BobbinLogicTailPrimeRotor.lean").read_text()
        _, trits = rotor.trace()
        signal = sum((0, 1, 3)[int(q)] << (2*j) for j, q in enumerate(trits))
        self.assertEqual(len(trits), 1506)
        self.assertIn(f"def seed : Nat :=\n  {rotor.SEED:#x}\n", source)
        self.assertIn(f"def signal : Nat :=\n  {signal:#x}\n", source)

    def test_compact(self):
        _, observed = rotor.read(67)
        self.assertEqual(observed, [((i+11) % 16, int(i % 16 == 5)) for i in range(67)])
        with self.assertRaises(ValueError):
            rotor.read(0)

    @skipUnless(EXE.is_file(), "large independent launch requires orbit_fast")
    def test_earlier_board(self):
        row = rotor.original()
        self.assertEqual(len(row.data), 64764)
        _, seed = rotor.recover()
        self.assertEqual(seed, rotor.compact().data)
        self.assertEqual(rotor.read(1234, extended=True)[1], rotor.read(1234)[1])

    @skipUnless(which("g++"), "requires a C++17 compiler")
    def test_search(self):
        scan = rotor.scan
        self.assertEqual(scan.trigger._pass(scan.SHORT_PREFIX, scan.trigger.REGISTER[0]),
                         (33, "2002020021220012122012201220202021202020"))
        src = Path(rotor.__file__).with_name("tail_charge.cpp")
        with TemporaryDirectory() as temp:
            exe = Path(temp) / "charge"
            run(["g++", "-O3", "-march=native", "-std=c++17", src, "-o", exe], check=True)
            output = run([exe, "A", "23"], text=True, capture_output=True, check=True).stdout
            rows = [tuple(map(int, line.split())) for line in output.splitlines()[1:]]
            self.assertEqual(tuple(row[1] for row in rows), rotor.RUNS)
            self.assertEqual([row[2] for row in rows], [4]*6+[8]*15+[16]*2)
            self.assertEqual(rows[-1], (22, 704, 16, 64154, 3438, 1506, 0))
            b = run([exe, "B", "13"], text=True, capture_output=True, check=True).stdout
            self.assertEqual(b.splitlines()[-1].split()[4:], ["6693", "8854", "1"])
