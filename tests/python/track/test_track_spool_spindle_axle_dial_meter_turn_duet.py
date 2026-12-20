"""Check the two-counter arithmetic against raw, unedited Rule 30 runs."""

from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.track.spool import spindle_axle_dial_meter_turn_duet as duet
from research.track.spool import spindle_axle_dial_meter_turn_quart as quart


def initial(lane):
    arm = 10 if lane & 128 else 5
    value, direction = (lane >> 4) % 4, (lane >> 6) % 2
    seed = quart.seed(quart.PANELS[arm][0], value, direction)
    return (seed << 4) + lane % 16


def wire(j):
    k = (j+54) % 96
    a = (0x9A59EAA6154B51A2F3E52D2A >> k) & 1
    b = (0x55651AE51ACCD1530A152B3F >> k) & 1
    return (a+(b << 256))*((1 << 256)-1)


def states():
    for lane in range(128):
        yield duet.decode(f"{lane:07b}")


class Certificate(TestCase):
    def test_packed(self):
        v = sum(((initial(j) >> i) & 1) << (256*i+j) for i in range(55) for j in range(256))
        width = 55*256
        mask = (1 << width)-1
        border = [wire(t) << width for t in range(96)]
        witness = v
        for k in range(1, 17):
            for t in range(768):
                v |= border[t % 96]
                v = (v ^ ((v >> 256) | (v >> 512))) & mask
            witness |= v << (k*width)
        table = sum(((v >> (256*i+j)) & 1) << (4*j+i) for i in range(4) for j in range(256))
        lean = Path(__file__).resolve().parents[3]/"Rule30"
        stem = "TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuet"
        self.assertIn("def witness := "+hex(witness), (lean/(stem+"Clock.lean")).read_text())
        self.assertIn("def perm := "+hex(table), (lean/(stem+".lean")).read_text())

    def test_free(self):
        rows = [duet.board(x) for x in states()]
        self.assertEqual(len({(x.data[7:], x.right) for x in rows}), 1)
        self.assertEqual(len({x.data[:7] for x in rows}), 128)
        self.assertEqual({(x.start, len(x.data), x.left, len(x.right)) for x in rows},
                         {(2, 199, "0", 20)})
        for x in states():
            self.assertEqual(duet.decode(duet.board(x).data[:7]), x)
            self.assertEqual(x.step().step().step().step(), x)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Orbit(TestCase):
    def test_return(self):
        t = duet.PERIOD
        for x in states():
            row = duet.board(x, "1011001")
            _, (data,) = sample(row, [(t, t+2, 219)])
            expected = duet.board(x.step())
            self.assertEqual(data, expected.data+expected.right)

    def test_autonomous(self):
        x = duet.Data(1, 1, 0, 0, 0, 2)
        _, visits = duet.observe(duet.board(x), 3)
        self.assertEqual(visits, [x, x.step(), x, x.step()])
        self.assertEqual([u.sign for u in visits], [0, 1, 0, 1])
        self.assertEqual([u.acc for u in visits], [2, 3, 2, 3])

    def test_separate_sign_intervention(self):
        x = duet.Data(1, 1, 0, 0, 0, 2)
        t = duet.PERIOD
        _, visits = duet.observe(duet.board(x), 2, flip=(t, t+4))
        self.assertEqual(visits[:2], [x, x.step()])
        self.assertEqual(visits[2], x.step()._replace(sign=0).step())
        self.assertEqual(visits[2].acc, 0)


if __name__ == "__main__":
    main()
