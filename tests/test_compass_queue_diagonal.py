from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.compass_queue.overview.compass_queue import header, launch
from research.compass_queue.diagonal.compass_queue_diagonal import column, date, decode, recover, replay, shadow
from research.compass.siren_wake.compass_siren_wake import Diagram
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words


class TestQueueDiagonal(TestCase):
    def test_equal_length_controls(self):
        for size in (1, 2, 5):
            for mark in range(size):
                for depth in (0, 1, 7):
                    for modulus in (1, 2, 3, 7, 14, 17):
                        for siren in (False, True):
                            p = shadow(size, mark, depth, modulus, siren)
                            self.assertEqual(set(p.quiet), {"0"})
                            self.assertEqual(len(p.marked), len(p.quiet))
                            self.assertEqual(p.marked[:depth], p.quiet[:depth])
                            self.assertEqual(p.marked.index("1") % size, mark)
                            self.assertGreater(p.difference, 0)
                            self.assertEqual(p.difference % modulus, 0)
                            self.assertEqual(p.difference % (1 << depth), 0)

    def test_ordinary_site(self):
        p = Program(("",))
        board = Board(0, header(p))
        for w in words(2):
            diagram = Diagram.queue(p, w, 0)
            t = board.P*launch(0, w)+1
            _, bits = sample(Row(board.header), [(t+i, t, 1) for i in range(49)], "python")
            received = column(diagram.rows[0], diagram.origin, 48)
            self.assertEqual(received, tuple(map(int, bits)))
            y = recover(p, received)
            self.assertEqual(y >> (diagram.origin-48), diagram.rows[0] >> (diagram.origin-48))

    def test_sharp_times(self):
        p = Program(("",))
        for w in words(2):
            origin = Diagram.queue(p, w, 0)
            empty = column(origin.rows[0], origin.origin, 64)
            for bit in "01":
                v = Diagram.queue(p, w+bit, 0)
                live = column(v.rows[0], v.origin, 64)
                t = date(p, 3*len(w)+(1 if bit == "1" else 2))
                self.assertEqual(live[:t], empty[:t])
                self.assertNotEqual(live[t], empty[t])

    def test_serial(self):
        for p in (Program(("",)), Program(("1",))):
            for w in words(2):
                grid = Diagram.queue(p, w, 0)
                c = column(grid.rows[0], grid.origin, date(p, 3*len(w)+2))
                self.assertEqual(decode(p, c), w)
                with self.assertRaises(ValueError):
                    decode(p, c[:-1])

    @skipUnless(which("c++"), "native suffix replay needs a C++ compiler")
    def test_generated_crossing(self):
        src = Path(__file__).resolve().parents[1]/"native/compass_siren_wake.cpp"
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/"wake"
            run(["c++", "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
            r = replay(exe)
        self.assertEqual(r.first_mismatch, 45)
        self.assertEqual(r.recovered, "1")
        self.assertEqual(r.dates, (0, 651198464, 651984896))
        self.assertEqual(r.ordinary, (False, False, True))
        self.assertEqual(r.edited, (False, False, False))
        self.assertEqual(r.crossing, (1, 0))
        self.assertEqual(r.furthest_ray, -53)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            shadow(1, 0, 0, 0)
        with self.assertRaises(ValueError):
            column(1, 4, 5)
        with self.assertRaises(ValueError):
            recover(Program(("",)), ())
