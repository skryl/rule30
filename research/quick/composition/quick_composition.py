"""Two self-identifying, causally connected instructions on Rule 30."""
from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import subprocess

from research.general.orbits.orbits import sample
from research.quick.cutoff.quick_cutoff import compile_row
from research.general.rule30.rule30 import Row

LABELS = {"101010111001011": 0, "101010111011100": 1}
MASK = (1 << 26) - 1

# Indexed by g + 16*h + 256*use_a. Bits 26..31 give the number of passes.
CODES = (
    0x6206396e, 0x5503fbc1, 0xac103b33, 0x644430e8, 0x5e3ae458, 0x6b95a0d0, 0x57cb6f38, 0x4bc6f110,
    0x6b95d4a6, 0x561eb095, 0x6e4772bd, 0x51126731, 0x622c7b58, 0x5e5694a4, 0x77a8fd00, 0x5d260597,
    0x4e24eb9f, 0x5812aa29, 0x5bd61f40, 0x64f6d5d7, 0x60ea7638, 0x5a7bec9d, 0x48e4e004, 0x4c11b110,
    0x55edd16b, 0x593683ca, 0x5a0710fc, 0x69e4131e, 0x4c4dafc1, 0x57d22b93, 0x5608208c, 0x50e5fb74,
    0x53e50b42, 0x50e2718d, 0x5e500443, 0x55f52d79, 0x665ccf48, 0x6e3e0a48, 0x549d0c58, 0x60020ab4,
    0x4a615d07, 0x508272d5, 0x4c82e711, 0x680098a1, 0x6ddcf9a5, 0x5479631a, 0x57e7ffbc, 0x5de29d17,
    0x60e65e2e, 0x484f3541, 0x461156f2, 0x5230b390, 0x63b338d8, 0x48ec9f90, 0x54392af4, 0x4fb87890,
    0x4d2dc12b, 0x4662d8fd, 0x53f8977c, 0x51c4d4b3, 0x549dd3aa, 0x55d29dd0, 0x5c244b65, 0x6231715d,
    0x4255d167, 0x49292bf7, 0x44ec5cc0, 0x44ed45c4, 0x703b3f0e, 0x593d0f56, 0x551f91f4, 0x643c6395,
    0x5a24a99d, 0x4424f015, 0x6889676b, 0x561741af, 0x5cef88be, 0x590ddbbe, 0x544c92bc, 0x55133974,
    0x549ae992, 0x4932700f, 0x51d1bc49, 0x46244ec4, 0x60774eb8, 0x621954c8, 0x53a126e1, 0x466bd110,
    0x5076a91e, 0x4a6543c2, 0x4a6af5f2, 0x44486621, 0x4dc9ec9e, 0x5812f255, 0x3426818c, 0x488a0cf4,
    0x59c6079e, 0x48990941, 0x5cf8df9e, 0x4c3db877, 0x548ad8b8, 0x4e419267, 0x4bacad34, 0x49db9fb4,
    0x4bcbe62f, 0x483c38e3, 0x4dd7b21b, 0x501ed6ab, 0x578cee00, 0x49f5f86a, 0x55d53ee0, 0x4c800797,
    0x4c3fb7bb, 0x400f3541, 0x4e162040, 0x47abdd79, 0x4879d878, 0x5523ffd6, 0x5408dc0c, 0x4876f6c3,
    0x452b28b1, 0x4c77c43e, 0x5bfaa711, 0x4f8ee90b, 0x57f2e6ae, 0x4f996e26, 0x39012cd4, 0x4879c8e1,
    0x49d705a6, 0x4439fb02, 0x4c850440, 0x49d783d1, 0x4c3a9f38, 0x4903d490, 0x582082d8, 0x54102ab4,
    0x4a1da591, 0x504822db, 0x5823df51, 0x4e4a1a94, 0x581df586, 0x58803135, 0x5091d86c, 0x5094374f,
    0x52559512, 0x5072e76f, 0x4a134c40, 0x46682179, 0x4e0ac800, 0x547e0910, 0x504cbca4, 0x4a78a710,
    0x46185e2a, 0x4a13e00d, 0x4feab443, 0x520a36b9, 0x5c4df412, 0x49339406, 0x49edfcf4, 0x4dc9d084,
    0x45ef5ebb, 0x4a5636d9, 0x61e6275c, 0x5654a139, 0x55d0d97f, 0x512f9790, 0x525eb458, 0x4e7c20f9,
    0x46321be9, 0x53e6b64d, 0x57fe9e9d, 0x5a071f6f, 0x4ce5c2ea, 0x43fc37ff, 0x4bcecef9, 0x538cedcc,
    0x6226c192, 0x4c21ecbb, 0x54119aa0, 0x508499db, 0x5bd10de7, 0x539c9f90, 0x4475cf38, 0x3c1e2b10,
    0x4cfdc982, 0x50f4398d, 0x4928009d, 0x5532b5db, 0x4c940ae3, 0x48e64c8d, 0x4a08ec34, 0x50ec6b94,
    0x4bead1bb, 0x3c110f35, 0x4e405f08, 0x41177f79, 0x57da8e78, 0x44e4ab90, 0x40390458, 0x5105ec31,
    0x3c747f6a, 0x44fd2823, 0x3e2a62e4, 0x4a0f376b, 0x49fbd03a, 0x4d09a061, 0x3d0b42bc, 0x4c87f7a1,
    0x553b4b43, 0x43874210, 0x4ff9ace8, 0x408daf79, 0x4de7f678, 0x4dd26110, 0x47a1e6f4, 0x4011d148,
    0x46693591, 0x444710df, 0x4cff0f24, 0x4c462a47, 0x49d2b1bc, 0x404ae9d0, 0x3c22bc8c, 0x4813bb94,
    0x4dd7af69, 0x484f0210, 0x5792fce8, 0x55025f08, 0x441063b8, 0x4a032b30, 0x3ce66c0c, 0x447e5eb4,
    0x407ee266, 0x4097cc75, 0x55e4e4fc, 0x48393a47, 0x490e983a, 0x403bd7ff, 0x40039c7c, 0x48ee6f97,
    0x579ee992, 0x48711441, 0x587141e9, 0x43ea8c60, 0x492e45d8, 0x53976b30, 0x484086f4, 0x44892f79,
    0x404e9fca, 0x4c43d615, 0x47ca1f2d, 0x4a512ceb, 0x4a33b771, 0x403ba6b5, 0x3a03e58c, 0x44907d4f,
    0x6206396e, 0x5503fbc1, 0xac103b33, 0x644430e8, 0x5e3ae458, 0x6b95a0d0, 0x57cb6f38, 0x4bc6f110,
    0x6b95d4a6, 0x561eb095, 0x6e4772bd, 0x51126731, 0x622c7b58, 0x5e5694a4, 0x77a8fd00, 0x5d260597,
    0x4c9437b3, 0x5be7c441, 0x4ffbfcc0, 0x5d2686b7, 0x502558a6, 0x5c9bba3e, 0x591e4af4, 0x581deb0c,
    0x4c98dd07, 0x4fd478e3, 0x5fb9df24, 0x62362db9, 0x5c39d7bc, 0x53d04fff, 0x66478dec, 0x4e69b4f4,
    0x6cf7196d, 0x550b0655, 0x5e12f22f, 0x3b8b4379, 0x64402958, 0x5bb3eda5, 0x525eec94, 0x488b8b10,
    0x507e5646, 0x512a82a3, 0x62068e6c, 0x5d11d9d6, 0x64851f17, 0x5023c870, 0x5dc8d3d4, 0x580766e1,
    0x60e65e2e, 0x484f3541, 0x461156f2, 0x5230b390, 0x63b338d8, 0x48ec9f90, 0x54392af4, 0x4fb87890,
    0x4d2dc12b, 0x4662d8fd, 0x53f8977c, 0x51c4d4b3, 0x549dd3aa, 0x55d29dd0, 0x5c244b65, 0x6231715d,
    0x5fc842a6, 0x4e4cca6f, 0x5e1f6931, 0x5bc190f9, 0x604bf0d2, 0x5e229c39, 0x440211f4, 0x4a111110,
    0x4c084582, 0x49c87b15, 0x6a34d7db, 0x58712981, 0x5dc5e0f3, 0x54f7ec10, 0x77dbef51, 0x664c2365,
    0x68927e92, 0x4c4677fc, 0x604fe6e9, 0x4e5bdd79, 0x638baaee, 0x44e21667, 0x4bb491f4, 0x3e6deb0c,
    0x67918683, 0x4d07cd06, 0x61e6fa1b, 0x59ce0c79, 0x509fb99a, 0x48746526, 0x5048fde0, 0x48f9af04,
    0x562f273e, 0x50802455, 0x5fb8020e, 0x510ae3d4, 0x4c485178, 0x4f8740a7, 0x5813b014, 0x4d03b890,
    0x4673a6f5, 0x44ef4f15, 0x4882090b, 0x59fe5a47, 0x4a643298, 0x4ba0e246, 0x45338d04, 0x4ff94137,
    0x4c8948b8, 0x4ce45b07, 0x427dcc49, 0x53f25e50, 0x481f15b8, 0x44e05790, 0x5234ca4c, 0x41f6470c,
    0x567c4063, 0x4bc63bb9, 0x5e540443, 0x4e22b8bb, 0x5049fe00, 0x43bc0eb5, 0x448baad4, 0x4c257d37,
    0x4c4216bb, 0x479bba55, 0x5fa09d9d, 0x5422db77, 0x59e08f38, 0x49055b90, 0x55c50c58, 0x51ff82c8,
    0x54045aa3, 0x520be00d, 0x51cf6b11, 0x61216747, 0x58e3863f, 0x580274f0, 0x508b9193, 0x50fb2bcf,
    0x4c9fdebb, 0x5086db77, 0x4c8a2440, 0x544e9973, 0x5bd54258, 0x5e51ef10, 0x4c87b458, 0x3c120b10,
    0x43b4987b, 0x401c6735, 0x55e8465c, 0x59cabfa2, 0x5527ea05, 0x55f5b11a, 0x4d0a8dec, 0x493e7974,
    0x53a9ee00, 0x5e2c0d7d, 0x561c5cff, 0x411200f9, 0x68809a25, 0x4dc4fbba, 0x58137f38, 0x441f8b10,
    0x4ba160ca, 0x508508d5, 0x4130eb11, 0x4fa3b921, 0x5d2635bf, 0x5228e4f0, 0x5479cdbf, 0x5442c2d3,
    0x590cc938, 0x40908141, 0x4812f7c5, 0x53d3250b, 0x5899e5d8, 0x4c82fb90, 0x4fea3ef4, 0x444df948,
    0x45f80d91, 0x422561d5, 0x4025fb11, 0x4c72b911, 0x4ce947fa, 0x4bfdb54a, 0x4827a5e1, 0x4913a8e8,
    0x4bead1bb, 0x3c110f35, 0x4e405f08, 0x41177f79, 0x57da8e78, 0x44e4ab90, 0x40390458, 0x5105ec31,
    0x3c747f6a, 0x44fd2823, 0x3e2a62e4, 0x4a0f376b, 0x49fbd03a, 0x4d09a061, 0x3d0b42bc, 0x4c87f7a1,
    0x50206708, 0x4933fd41, 0x4c906708, 0x47b9cd73, 0x4c4b3dd8, 0x404492bf, 0x4494ca4c, 0x407bcf00,
    0x4deb87c6, 0x44fb088d, 0x4e5420fc, 0x48ed12ab, 0x4a02a5da, 0x425a0e22, 0x4a73ea4c, 0x44423084,
    0x59e0e47b, 0x409fc0f7, 0x4de83cff, 0x4a7a4379, 0x452ba8b8, 0x52411d27, 0x551b0ac8, 0x46525110,
    0x448a5717, 0x42487a55, 0x4a66b21b, 0x481dff6b, 0x487898fa, 0x464a17ff, 0x40073254, 0x41f02337,
    0x579ee992, 0x48711441, 0x587141e9, 0x43ea8c60, 0x492e45d8, 0x53976b30, 0x484086f4, 0x44892f79,
    0x404e9fca, 0x4c43d615, 0x47ca1f2d, 0x4a512ceb, 0x4a33b771, 0x403ba6b5, 0x3a03e58c, 0x44907d4f,
)


@dataclass(frozen=True)
class Job:
    g: int
    h: int
    use_a: bool
    a: int
    b: int

    def __post_init__(self):
        if self.g not in range(16) or self.h not in range(16):
            raise ValueError("each opcode must be in 0..15")
        if not {self.use_a, self.a, self.b} <= {0, 1}:
            raise ValueError("each operand and the selector must be a bit")

    @property
    def code(self):
        return CODES[self.g + 16*self.h + 256*self.use_a]

    @property
    def limit(self):
        return 8*(self.code >> 26)

    @property
    def word(self):
        return 0x7D | (self.a << 1) | (self.b << 7) | ((self.code & MASK) << 8)

    def seed(self):
        lo, body = compile_row(self.word, self.limit)
        return Row(f"{body:0{35-lo}b}"[::-1], lo, "01")

    def outputs(self, replace=None):
        if replace not in (None, 0, 1):
            raise ValueError("replacement must be a bit")
        first = (self.g >> (self.a+2*self.b)) & 1
        v = first if replace is None else replace
        operand = self.a if self.use_a else self.b
        return first, (self.h >> (operand+2*v)) & 1

    def replay(self, replace=None, backend="auto", extra=32):
        """Read every tick, including after the detector cutoff."""
        if extra < 4:
            raise ValueError("include four ticks after the cutoff to see the final copies")
        first, second = self.outputs(replace)
        row = self.seed()
        v = first if replace is None else replace
        windows = [(t, -6, 15) for t in range(self.limit+extra+1)]
        name, cells = sample(row, windows, backend)
        at = next(i for i, c in enumerate(cells) if c in LABELS)
        if first != v:
            name, cells = sample(row, windows, backend, flip=(at+4, 2))
        hits = [(t, LABELS[c]) for t, c in enumerate(cells) if c in LABELS]
        assert len(hits) == 2 and hits[0] == (at, first)
        assert hits[1][1] == second and at+4 < hits[1][0] <= self.limit-4
        assert cells[4][7:9] == str(self.a)*2
        for t, bit in hits:
            assert cells[t][10] == cells[t+4][8] == str(bit)
            assert cells[t+8][7:9] == str(v if t == at else bit)*2
        return name, hits


def search(backend="auto", stop=1 << 26, start=0):
    exe = REPO_ROOT.joinpath("composition_search")
    result = subprocess.run([exe, backend, str(stop), str(start)],
                            capture_output=True, text=True, check=True)
    items = (map(int, line.split()) for line in result.stdout.splitlines())
    return result.stderr.strip(), {g+16*h+256*side: code for side, g, h, code in items}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", type=int, nargs="?", default=6)
    parser.add_argument("h", type=int, nargs="?", default=2)
    parser.add_argument("a", type=int, nargs="?", default=1)
    parser.add_argument("b", type=int, nargs="?", default=1)
    parser.add_argument("--use", choices=("a", "b"), default="a")
    parser.add_argument("--replace", type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto", choices=("auto", "avx512", "avx2", "scalar"))
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.search:
        message, table = search(args.backend)
        assert tuple(table[k] for k in range(512)) == CODES
        print(message, "and matched all 512 stored programs")
    if args.check:
        for side, g, h, a, b, v in product(range(2), range(16), range(16), *([range(2)]*3)):
            name, _ = Job(g, h, side, a, b).replay(v, args.backend)
        print(name, "matched 2,048 ordinary orbits and 2,048 single-cell comparisons")
    if not (args.check or args.search):
        job = Job(args.g, args.h, args.use == "a", args.a, args.b)
        name, hits = job.replay(args.replace, args.backend)
        print(name, f"program {job.code & MASK:07x}, cutoff {job.limit}")
        print(f"first  t={hits[0][0]:3}  G({job.a},{job.b}) = {hits[0][1]}")
        v = hits[0][1] if args.replace is None else args.replace
        print(f"second t={hits[1][0]:3}  H({job.a if job.use_a else job.b},{v}) = {hits[1][1]}")


if __name__ == "__main__":
    main()
