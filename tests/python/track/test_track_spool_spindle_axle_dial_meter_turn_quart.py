"""Reproduce the clock certificate and replay all 128 four-slot inputs."""

from itertools import product
from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.track.spool import spindle_axle_dial_meter_turn_quart as quart


def pack(words):
    return sum(((w >> i) & 1) << (128*i+j)
               for j, w in enumerate(words) for i in range(w.bit_length()))


def step(script, value, direction):
    if script[0] == "1":
        value = (value+(1 if direction else -1)) % 4
    else:
        direction ^= value % 2
    return script[1:]+script[0], value, direction


def execute(script, value, direction, last):
    out = []
    for k in range(last+1):
        s, v, d = step(script, value, direction)
        out.append(quart.Visit(k*quart.STRIDE, int(script[0]), direction, value, v))
        script, value, direction = s, v, d
    return out


class Certificate(TestCase):
    def test_witness(self):
        def clock(t):
            return ((0x9A59EAA6154B51A2F3E52D2A >> (t % 96)) & 1) + \
                2*((0x55651AE51ACCD1530A152B3F >> (t % 96)) & 1)

        v = pack(quart.seed(a, lo+2*hi, d)
                 for a, _ in quart.PANELS for lo, d, hi in product(range(2), repeat=3))
        wires = [pack(clock(t+p) for _, p in quart.PANELS for _ in range(8))
                 for t in range(96)]
        size = 128*51
        witness = v
        for k in range(1, 17):
            for t in range(768):
                v |= wires[t % 96] << size
                v = (v ^ ((v >> 128) | (v >> 256))) % (1 << size)
            witness |= v << (k*size)
        lean = Path(__file__).resolve().parents[3]/"Rule30"
        saved = (lean/"TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartClock.lean").read_text()
        self.assertIn("def witness := "+hex(witness), saved)

    def test_uniform_tails_and_literal_operands(self):
        rows = [quart.board(f"{p:04b}", v, d) for p, v, d in product(range(16), range(4), range(2))]
        self.assertEqual(len({z.right for z in rows}), 1)
        self.assertEqual({(z.start, len(z.data), z.left, len(z.right)) for z in rows},
                         {(6, 195, "0", 20)})
        for p in range(16):
            group = rows[8*p:8*p+8]
            self.assertEqual(len({z.data[:3] for z in group}), 8)
            self.assertEqual(len({z.data[3:] for z in group}), 1)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Orbit(TestCase):
    def test_complete_return(self):
        # Every program and operand reaches the same 195-site format.
        for p, v, d in product(range(16), range(4), range(2)):
            s = f"{p:04b}"
            t, j = quart.address(1)
            _, (raw,) = sample(quart.board(s, v, d), [(t, j, 215)])
            expected = quart.board(*step(s, v, d))
            self.assertEqual(raw, expected.data+expected.right)

    def test_scripts(self):
        for p in range(16):
            script = f"{p:04b}"
            _, visits = quart.observe(quart.board(script, 1, 0), 16)
            self.assertEqual(visits, execute(script, 1, 0, 16))

    def test_edit(self):
        for script, shift, target in [("0000", 4, "1111"), ("1111", 4, "0000"),
                                      ("0100", 5, "0001"), ("1101", 1, "1101")]:
            row = quart.board(script, 2, 1)
            k = 4
            before = execute(script, 2, 1, k)
            flip = quart.edit(k, shift)
            _, out = quart.observe(row, k+8, flip=flip)
            self.assertEqual(out[:k], before[:k])
            future = execute(target, before[k].value, before[k].direction ^ int(shift != 4), 8)
            self.assertEqual(out[k].written, future[0].written)
            for u, v in zip(out[k+1:], future[1:], strict=True):
                self.assertEqual(u[1:], v[1:])


if __name__ == "__main__":
    main()
