"""The finite moving strip and the full light cones are separate replays."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import period20_memory as mem
from research.general.orbits.orbits import sample
from research.general.ruler.ruler import XOR


class BankStrip(TestCase):
    @classmethod
    def setUpClass(cls):
        work = TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.exe = Path(work.name) / "bank"
        src = Path(mem.__file__).with_name("period20_bank.cpp")
        run([os.environ.get("CXX", "c++"), "-std=c++17", "-march=native",
             "-Wall", "-Wextra", "-O3", str(src), "-o", str(cls.exe)], check=True)
        cls.rows = [mem.bank(v) for v in range(4)]
        cls.source = "".join(x.data[-128:]+"\n" for x in cls.rows)

    def trace(self, times):
        text = self.source+"".join(f"{t}\n" for t in times)
        result = run([self.exe], input=text, text=True, capture_output=True, check=True)
        for t, line in zip(times, result.stdout.splitlines(), strict=True):
            tick, *rows = line.split()
            self.assertEqual(int(tick), t)
            self.assertEqual(list(map(len, rows)), [128]*4)
            yield rows

    def test_full_cones(self):
        times = [*range(131), 134, 134, 161, 189, 190, 397, 999, 1215, 1500]
        packed = list(self.trace(times))
        for v, x in enumerate(self.rows):
            windows = [(t, t-78, 128) for t in times]
            _, actual = sample(x, windows)
            self.assertEqual([r[v] for r in packed], actual)

    def test_malformed(self):
        for text in ("001\n", self.source+"100\n97\n", self.source+"-1\n"):
            result = run([self.exe], input=text, text=True, capture_output=True)
            self.assertEqual(result.returncode, 2)

    @skipUnless(os.getenv("RULE30_BANK_LONG") == "1",
                "set RULE30_BANK_LONG=1 for eight billion ticks")
    def test_first_taps(self):
        # The smaller observed common return is a finite check independent
        # of the larger bound used by the Lean proof.
        k = 335_544_320
        period = 3*k
        times = sorted({k//4, k//2, k} |
                       {period*m+i for m in range(9) for i in range(84)})
        states = dict(zip(times, self.trace(times), strict=True))
        for v in range(4):
            original = states[0][v]
            self.assertEqual(states[k][v][59:], original[59:])
            base = states[24][v]
            self.assertEqual(base[:59], (mem.PAD*3)[1:])
            taps = []
            for scale in (1, 2, 4, 8):
                new = states[24+period*scale][v]
                self.assertEqual(new[59:], base[59:])
                d = next(j for j in range(59) if new[58-j] != base[58-j])
                if taps:
                    self.assertGreater(d, taps[-1])
                taps.append(d)
                tick = 24 + 12*(d//20) + XOR[d % 20]
                for m in range(8//scale+1):
                    wait = period*scale*m
                    self.assertEqual(int(states[wait+24][v][58-d]),
                                     int(base[58-d]) ^ (m % 2))
                    self.assertEqual(int(states[wait+tick][v][58-d]),
                                     (v != 3) ^ (m % 2))
            self.assertEqual(tuple(taps), ((8, 11, 16, 17), (3, 9, 11, 15),
                                           (3, 7, 8, 10), (0, 4, 8, 9))[v])
            for i in range(3):
                d, neighbor = taps[i:i+2]
                tick = 24 + 12*(d//20) + XOR[d % 20]
                records = [states[m*period+tick][v] for m in range(0, 9, 2**i)]
                samples = [(int(row[58-d]), int(row[58-neighbor])) for row in records]
                sign = samples[0][1] ^ samples[1][1] ^ samples[0][0]
                for (x, y), (_, new) in zip(samples, samples[1:]):
                    self.assertEqual(new, y ^ (sign ^ x))
                width = 3-i
                for start in (0, 1):
                    values = {tuple(row[58-j] for j in taps[i:i+width])
                              for row in records[start:start+2**width]}
                    self.assertEqual(len(values), 2**width)


if __name__ == "__main__":
    main()
