from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.siren_wake.compass_siren_wake import Diagram, Receiver, generated, path, strip
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words


class TestSirenWake(TestCase):
    def test_raw_pairs(self):
        p = Program(("",))
        board = Board(0, header(p))
        grid = Diagram.queue(p, "01", 45)
        for k in (0, 2, 9, 45):
            t = (launch(0, "01")+k)*board.P+1
            windows = [(t+u, t-2-u, 2) for u in range(1, 30)]
            _, raw = sample(Row(board.header), windows, "python")
            read = tuple(int(x) for pair in raw for x in reversed(pair))
            self.assertEqual(read, tuple(path(grid.rows[k], grid.origin))[:len(read)])

    def test_third_record(self):
        for p in (Program(("",)), Program(("0",)), Program(("1", "0"))):
            for w in words(3):
                grid = Diagram.queue(p, w, 73)
                reading = Receiver(len(p.rules), grid).listen()
                if not w:
                    gaps = (1, 3, 7)
                elif w.startswith("0"):
                    gaps = (1, 3, 11)
                elif w.startswith("11"):
                    gaps = (1, 9, 73)
                else:
                    gaps = (1, 9, 25)
                self.assertEqual(reading.records, tuple(n*grid.stride for n in gaps))
                self.assertEqual(reading.signal, w.startswith("11"))
                grid.verify()

    def test_authentication_and_empty(self):
        p = Program(("1", "0"))
        grid = Diagram.queue(p, "1", 4096)
        visits = tuple(Receiver(2, grid).visits(8))
        expected = tuple((launch(3*i, w)-7)*grid.stride
                         for i, (_, w) in enumerate(p.states("1", 8)))
        self.assertEqual(tuple(v.launch for v in visits), expected)
        self.assertFalse(any(v.signal for v in visits))
        grid.verify()

    def test_one_flip(self):
        p = Program(("",))
        grid = Diagram.queue(p, "11", 73)
        calibration = Diagram.queue(p, "", 15)
        d = calibration.cut(15*grid.stride)
        changed = grid.rows[0] ^ (1 << (grid.origin-2-d))
        other = Diagram(grid.d, changed, 25)
        self.assertTrue(Receiver(1, grid).listen().signal)
        self.assertFalse(Receiver(1, other).listen().signal)
        self.assertEqual(tuple(path(grid.rows[9], grid.origin))[d-1], 1)
        self.assertEqual(tuple(path(other.rows[9], other.origin))[d-1], 0)
        other.verify()

    @skipUnless(which("c++"), "native suffix replay needs a C++ compiler")
    def test_real_generated_launch(self):
        src = Path(__file__).resolve().parents[3]/"native/compass_siren_wake.cpp"
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/"wake"
            run(["c++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
            x = 0xFE2AB19F52244580AE22893847612909
            self.assertEqual(strip(x, 57, 10, exe), [evolve(x, 57*i) for i in range(11)])
            test = generated(exe)
        self.assertEqual(tuple(v.signal for v in test.visits), (False, False, True))
        self.assertEqual(tuple(v.launch for v in test.visits), (0, 651198464, 651984896))
        self.assertEqual(test.flip, (651984896, 651984851))
        self.assertEqual(test.crossing, (670859286, 670859241))
        self.assertEqual(test.visits[-1].records[-1], 153092096)
        self.assertEqual(test.altered.records[-1], 52428800)
        self.assertFalse(test.altered.signal)
        self.assertGreater(test.checked_cuts, 6000)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            strip(1 << 128, 1, 1)
        with self.assertRaises(ValueError):
            Diagram(1, 0, 0).cut(1)
        with self.assertRaises(ValueError):
            Diagram(1, 1 << 123, 0).cut(0)
