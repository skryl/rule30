from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


class SwitchChainTest(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.program = chain.compile_program(2)

    def test_prefixes(self):
        self.assertEqual(self.program.taps, (7, 9, 13))
        self.assertEqual(self.program.patches, (3603, 2195, 19, 6803))
        self.assertEqual(chain.replay(self.program), 8)
        for q in range(4):
            p = self.program.install(q, 5)
            self.assertEqual(p >> 13, 5)
            self.assertEqual(p % 512, self.program.install(q ^ 2) % 512)

    def test_one_cell_control(self):
        self.assertEqual(self.program.isolate(1), (9, 147))
        # At the first stage the ninth payload index is flipped. That
        # generated result later selects a write to the same old operand.
        a, b = chain.trace([41107, 41619], 62)
        self.assertEqual(a[0] ^ b[0], 1 << 9)
        for bit, words in enumerate((a, b)):
            self.assertEqual(words[14] >> 9 & 1, 1-bit)
            self.assertEqual(words[30] >> 9 & 1, bit)
            self.assertEqual(words[30] >> 13 & 1, 0)
            self.assertEqual(words[62] >> 13 & 1, bit)

    def test_invalid(self):
        for key, suffix in ((4, 0), (-1, 0), (2, -1)):
            with self.assertRaises(ValueError):
                self.program.install(key, suffix)
        with self.assertRaises(ValueError):
            self.program.isolate(2)
        with self.assertRaises(ValueError):
            chain.compile_program(0)
        with self.assertRaises(ValueError):
            chain.trace([1 << 17], 1, width=17)

    @skipUnless(chain.switch.EXE.is_file(), "build orbit_fast")
    def test_straight_cone(self):
        inputs = [19, 275, 41107, 41619]
        for load, direct in zip(inputs, chain.trace(inputs, 2)):
            _, full, _ = chain.switch.observations(0, load, 2, "auto", width=32)
            self.assertEqual(direct, full)

    @skipUnless(getenv("RULE30_PRIME_SWITCH") == "1", "set RULE30_PRIME_SWITCH for long replays")
    def test_native_literal(self):
        self.assertEqual(chain.physical(self.program, 1)[1:],
                         (9, 13, [41107, 41619], [0, 1], [0, 0], [0, 1]))

    @skipUnless(getenv("RULE30_PRIME_SWITCH") == "1", "set RULE30_PRIME_SWITCH for long replays")
    def test_another_rank(self):
        for d, taps in enumerate(((7, 9, 13, 14), (7, 9, 11, 13))):
            result = chain.compile_program(3, d)
            self.assertEqual(result.taps, taps)
            self.assertEqual(chain.replay(result), 16)
