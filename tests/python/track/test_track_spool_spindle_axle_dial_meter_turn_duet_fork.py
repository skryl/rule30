"""Both live branches of the controller and its separate sign intervention."""

from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.general.lamp_stop import borrow_toggle_write as write
from research.general.lamp_stop import borrow_toggle_fork as receiver
from research.track.spool import spindle_axle_dial_meter_turn_duet as duet
from research.track.spool import spindle_axle_dial_meter_turn_duet_fork as fork


def gate(bits):
    b, g, h, d, l = map(int, bits)
    if g or h:
        return 1-b
    return b if l else (1-d)*(1-b)


def register(bits, last=3):
    b, g, h, d, l = map(int, bits)
    x = duet.Data(h, d, l, g, b, 2)
    out = []
    for _ in range(last):
        x = x.step()
        out.append(x)
    return tuple(out)


class Loader(TestCase):
    def test_columns(self):
        for script in ("H", "F", "R", "0", "1", "R01FHR"):
            expected = write.install(script).data[:-24]
            self.assertEqual(fork.stock(script), expected[-288*len(script):])

    def test_prefix(self):
        for script, k in (("FR", 0), ("R1F0HR", 5)):
            x = fork.link("00110", script, k)
            y = fork.source("00110", k)
            short = fork.prefix(script, k)+y.data
            self.assertEqual(x.data[-len(short):], short)

    def test_literals(self):
        all_rows = [fork.source(f"{j:05b}", 42) for j in range(32)]
        self.assertEqual({x.start for x in all_rows}, {97})
        self.assertEqual(len({(x.data[:2], x.data[7:], x.left, x.right) for x in all_rows}), 1)
        self.assertEqual([x.data[2:7] for x in all_rows], [f"{j:05b}" for j in range(32)])


@skipUnless(EXE.is_file(), "build orbit_fast")
class Live(TestCase):
    def test_fork(self):
        for i in range(32):
            bits = f"{i:05b}"
            x = fork.source(bits, 0)
            windows = [(8, x.start, 1)]
            for j in range(32):
                t, p = receiver.date(j), x.start-6-2*j
                windows.extend(((t, p, 1), (t+1, p-1, 4), (t+2, p-2, 4)))
            _, (written, *data) = sample(x, windows)
            self.assertEqual(int(written), 1-gate(bits))
            for j, (raw, first, second) in enumerate(zip(*[data[i::3] for i in range(3)], strict=True)):
                b = gate(bits) ^ (j % 2)
                self.assertEqual(int(raw), b)
                self.assertEqual(first, f"{b}1{1-b}0")
                self.assertEqual(second[0]+second[3], f"{1-b}{b}")

    def test_early_and_late_controls(self):
        for digits in product("01", repeat=3):
            value = "".join(digits)
            state = value+"11"
            out = fork.replay(value)
            registers = register(state)
            self.assertEqual(out.registers, registers)
            self.assertEqual((out.written, out.landed, out.stored),
                             (1-gate(state), gate(state), gate(state)))
            east = registers[2]
            flag = (not east.sign and east.acc == 2) if digits[0] == "1" else east.acc == 3
            self.assertEqual(out.first_hit, fork.REPORT if flag else None)

    def test_independent_intervention(self):
        for value, age in (("100", 8), ("110", 57), ("011", 98)):
            out = fork.replay(value, flip=age)
            self.assertEqual(out.registers, register(value+"11"))
            new = 1-gate(value+"11")
            self.assertEqual(out.stored, new)
            self.assertEqual(out.first_hit, fork.REPORT if new else None)


if __name__ == "__main__":
    main()
