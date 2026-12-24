"""Direct strip checks and complete compact physical launch replays."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain as chain


class ChainTests(unittest.TestCase):
    def test_prefix(self):
        for n in range(1, 9):
            for x in range(1 << n):
                z = sum(((x % (1 << i)).bit_count() % 2) << i for i in range(n))
                self.assertEqual(chain.prefix(x, n), z)

    def test_isolation(self):
        for block in range(16):
            if block & 2:
                for r in (0, 1):
                    output = block
                    for q in (1, 1-r, 3, 2, 0):
                        output = chain.step(output, q)
                    self.assertEqual(output, 3 + 8*((block & 1) and not r))

    def test_instructions(self):
        for op, controls in chain.COMMANDS.items():
            for x in (0, 1):
                block = 3+8*x
                for q in controls:
                    block = chain.step(block, q)
                self.assertEqual(block, 3+8*chain.execute(op, x))

    def test_encoder(self):
        for s in (1, 5, 17):
            x = chain.Row("11001110100100101"*18, -190, "010", "10")
            plan = ("stay", "flip", "zero", "one")
            patch = chain.compile_patch(x, 0, s, plan, backend="python")
            y = chain.replace(x, -len(patch), patch)
            positions = [(t, 2*s-t-4, 8) for t in range(s, s+5+3*len(plan))]
            _, (raw,) = chain.sample(x, positions[:1], backend="python")
            _, readings = chain.sample(y, positions, backend="python")
            self.assertEqual(readings[0], raw[0]+"110"+raw[4:])
            commands = [1, 1-int(raw[0]), 3, 2, 0]
            commands += [q for op in plan for q in chain.COMMANDS[op]]
            self.assertEqual([chain.state(a[2:4]) for a in readings], commands)

    @unittest.skipUnless((chain.port.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_launch(self):
        out = chain.verify(depth=1)
        self.assertEqual(out.taps, (30, 118))
        self.assertEqual(out.words, (1, 0))
        self.assertEqual(out.contact, 18448)
        self.assertEqual(out.start, 36965)
        self.assertEqual(out.truth[:5], ("0001", "0001", "1110", "1110", "0001"))
        self.assertEqual(out.chain_replays, 16)


if __name__ == "__main__":
    unittest.main()
