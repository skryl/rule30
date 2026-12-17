import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp.drum_east_lamp import (COPY, NAND, PRIME, SCRIPT, commands, install, literal_program,
                            literal_replay, literal_sites, packet, replay)
from research.general.orbits.orbits import EXE


class DrumEastLampTests(unittest.TestCase):
    def test_live(self):
        for a, b in itertools.product(range(2), repeat=2):
            row = install(a, b, 4)
            self.assertEqual((row[209], row[219]), (a, b))
            _, lamps, ports, _ = replay(a, b)
            self.assertEqual(lamps, f"{a}{b}"*2)
            self.assertEqual(ports, lamps)

    def test_causal_both_lanes(self):
        for a, b in itertools.product(range(2), repeat=2):
            _, seen, ports, _ = replay(a, b, lamps=(0, 1), right="1001")
            self.assertEqual(seen, f"{a}{b}{1-a}{1-b}")
            self.assertEqual(ports, f"{1-a}{1-b}"*2)

    def test_port_override(self):
        _, seen, ports, _ = replay(0, 1, lamps=(0,), writes="00")
        self.assertEqual(seen, "0100")
        self.assertEqual(ports, "1100")

    def test_backend(self):
        self.assertEqual(replay(0, 1, 1, lamps=(0,))[1:],
                         replay(0, 1, 1, "python", lamps=(0,))[1:])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_every_physical_gate_and_lamp_flip(self):
        for gate, a, b, flip in itertools.product(range(16), range(2), range(2), range(2)):
            with self.subTest(gate=gate, a=a, b=b, flip=flip):
                _, lamps, ports, states = replay(a, b, 1, program=(gate,),
                                                 lamps=(0,) if flip else ())
                result = (gate >> (2*(a ^ flip)+b)) & 1
                self.assertEqual((lamps, ports, states[-1]), (str(a), str(result), (b, result)))

    def test_computed_reuse(self):
        # NAND(1,1) writes a new zero. The next pending one and this
        # generated zero are the actual operands of the subsequent XOR.
        program = (NAND, 6, NAND, COPY)
        _, lamps, ports, states = replay(1, 1, program=program, right="110010")
        self.assertEqual((lamps, ports), ("1101", "0111"))
        self.assertEqual(states, ((1, 1), (1, 0), (0, 1), (1, 1), (1, 1)))
        # An edit after the first gate computes reverses its stored result.
        _, lamps, ports, states = replay(1, 1, program=program, writes="1")
        self.assertEqual((lamps, ports, states[1]), ("1110", "0010", (1, 1)))

    def test_controls(self):
        self.assertEqual(commands((COPY,)), PRIME+SCRIPT)
        for gate in range(16):
            slot = commands((gate,))[len(PRIME):]
            self.assertEqual((len(slot), slot[:329], slot[335:]), (660, SCRIPT[:329], SCRIPT[335:]))
        a = install(0, 0, 1, program=(NAND,))
        b = install(1, 1, 1, program=(NAND,))
        self.assertEqual([i for i in range(a.start, 698) if a[i] != b[i]], [209, 219])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_variable_delays(self):
        program = (NAND, 6, NAND, COPY)
        for a, b in itertools.product(range(2), repeat=2):
            normal = replay(a, b, program=program)
            slow = replay(a, b, program=program, waits=(1, 3, 0, 2), right="101")
            self.assertEqual(normal[1:], slow[1:])

    def test_paired_commands(self):
        for a, b in itertools.product(range(2), repeat=2):
            self.assertEqual(packet(a, b, 0) ^ packet(a, b, 1), 1 << 11)
        low = commands(("L",))
        high = commands(("H",))
        self.assertEqual([i for i, (x, y) in enumerate(zip(low, high)) if x != y],
                         [len(PRIME)+329])
        self.assertEqual(low[:len(PRIME)+330], commands(("l",))[:len(PRIME)+330])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_arrivals_and_rewrites(self):
        for a, b, code, flip in itertools.product(range(2), range(2), "LHlh", range(2)):
            with self.subTest(a=a, b=b, code=code, flip=flip):
                _, lamps, ports, states = replay(a, b, 3, program=(code, NAND, COPY),
                                                 pins=(0,) if flip else (), right="1001")
                v = (code.upper() == "H") ^ code.islower() ^ flip
                self.assertEqual((states[1], lamps, ports[0]), ((b, v), f"{a}{b}{v}", str(v)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_literal_stream(self):
        _, program, raw, lamps, _ = literal_replay("001101", 1, 0, right="1101")
        self.assertEqual((program, raw, lamps), ("LLlHLH", "001101", "10001101"))
        self.assertEqual(list(literal_sites(3)), [-10546, -23086, -35626])
        waits = (1, 0, 1, 2)
        _, program, raw, lamps, _ = literal_replay("1101", 0, 1, waits)
        self.assertEqual((program, raw, lamps), ("HlLl", "1101", "011101"))
        self.assertEqual(list(literal_sites(3, waits)), [-10546, -28786, -41326])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_first_different_source(self):
        def initial(bits):
            return install(1, 0, len(bits), program=literal_program(bits))
        x, y = initial("001"), initial("011")
        self.assertEqual(max(i for i in range(x.start, 698) if x[i] != y[i]), -23086)
        self.assertEqual([x[i] for i in literal_sites(3)], [0, 0, 1])
        self.assertEqual([y[i] for i in literal_sites(3)], [0, 1, 1])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_controlled_updates(self):
        for code, flip in itertools.product("UVuv", range(2)):
            targets = set()
            for a, b in itertools.product(range(2), repeat=2):
                with self.subTest(a=a, b=b, code=code, flip=flip):
                    _, lamps, ports, states = replay(a, b, 3, program=(code, COPY, COPY),
                                                     pins=(0,) if flip else (), right="0101")
                    v = a ^ (b & ((code in "Vu") ^ flip))
                    self.assertEqual((states[1], lamps, ports[0]), ((b, v), f"{a}{b}{v}", str(v)))
                    targets.add(states[1])
            self.assertEqual(len(targets), 4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_controlled_stream(self):
        data = "111010"
        _, program, raw, lamps, states = literal_replay(data, 0, 1, controlled=True)
        self.assertEqual((program, raw, lamps), ("VuVUuv", data, "01101010"))
        self.assertEqual(states[:4], ((0, 1), (1, 1), (1, 0), (0, 1)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            literal_program("10x")
        with self.assertRaises(ValueError):
            literal_program("101", (0,))
        with self.assertRaises(ValueError):
            replay(0, 0, 1, program=("H",), lamps=(0,))
        with self.assertRaises(ValueError):
            replay(0, 0, 1, program=(COPY,), pins=(0,))
        with self.assertRaises(ValueError):
            replay(0, 2)
        with self.assertRaises(ValueError):
            replay(1, 1, 1, lamps=(1,))
        with self.assertRaises(ValueError):
            replay(1, 1, 1, program=(16,))
        with self.assertRaises(ValueError):
            replay(1, 1, 3, program=(NAND,))
        with self.assertRaises(ValueError):
            replay(1, 1, 2, waits=(1, -1))
