"""Compare the executable Lean encoders and detectors with the scalar simulator."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rule30 import Row, latch_input, words
from wire import encode as wire_input
from fanout import code as fanout_code
from register import compile_gates, compile_fold, compile_nand


def bitlist(w):
    return "[" + ",".join("true" if c == "1" else "false" for c in w) + "]"


program = """
import Rule30
open Rule30

def tapes : List (List Bool) := [%s]
def compiled (w : List Bool) : String :=
  let formatBits := fun bits : List Bool => String.mk (bits.map fun b => if b then '1' else '0')
  formatBits (Latch.encoding.data w) ++ "," ++ toString (Wire.encoding.start w) ++ "," ++
    formatBits (Wire.encoding.data w) ++ "," ++ formatBits Wire.encoding.left.bits ++ "," ++
    formatBits Wire.encoding.right.bits
#eval IO.println (String.intercalate "\\n" (tapes.map compiled))
"""
inputs = list(words(5))
values = [bitlist(w) for w in inputs]
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=program % ",".join(values),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for word, actual in zip(inputs, lean.stdout.splitlines(), strict=True):
    latch, start, data, left, right = actual.split(",")
    if latch != latch_input(word).data or Row(data, int(start), left, right) != wire_input(word):
        raise AssertionError(f"compiler disagreement on {word!r}")
print(f"Lean and Python agree on {len(inputs)} latch and wire inputs")


# A zero row, alternating tails in both orientations (also nonminimal),
# a seam defect, nonminimal blank periods, offsets and empty patches.
cases = [
    (Row(""), 0), (Row("000", -2, "00", "000"), 3),
    (Row("1", 3), -1), (Row("1", -3), 4),
    (Row("", -1, "01", "01"), 0), (Row("", 0, "10", "01"), 0),
    (Row("0011", 2, "1010", "0001"), -1), (Row("01", -2, "0101", "1"), 4),
    (Row("101", -2, "111", "01"), 0), (Row("", 0, "00110", "100"), 3),
    (Row("", -1, "0", "001"), -4), (Row("0", 5, "001", "0"), 3),
]
probes = """
import Rule30
open Rule30 Rule30.Plan
def ask (e : Encoding) (i : Int) : List Bool :=
  [Probe.short e [] ⟨i, [false], by decide⟩ (.inl rfl),
   Probe.short e [] ⟨i, [true], by decide⟩ (.inr (.inl rfl)),
   Probe.short e [] ⟨i, [true, true], by decide⟩ (.inr (.inr rfl))]
def results : List (List Bool) := [%s]
#eval IO.println (String.intercalate "\\n" (results.map fun bs =>
    String.mk (bs.map fun b => if b then '1' else '0')))
"""
args = []
answers = []
for row, i in cases:
    args.append(f"ask ⟨⟨{bitlist(row.left)}, by decide⟩, ⟨{bitlist(row.right)}, by decide⟩, "
                f"fun _ => {row.start}, fun _ => {bitlist(row.data)}⟩ ({i})")
    d = abs(i-row.start) + len(row.left + row.data + row.right) + 2
    seen = set(row.cone(i, i+1, 21*d))
    answers.append("".join("1" if any(s[:len(p)] == p for s in seen) else "0"
                           for p in [(0,), (1,), (1, 1)]))
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=probes % ",".join(args),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for case, actual, expected in zip(cases, lean.stdout.splitlines(), answers, strict=True):
    if actual != expected:
        raise AssertionError(f"short alarm disagreement on {case!r}: {actual} != {expected}")
print(f"Lean and Python agree on {3*len(cases)} short alarm tests")


# The C++ clock search stops at the first certified tick. The Lean
# encoder uses a conservative settling time and a different phase search.
fanout = """
import Rule30
open Rule30 Fanout
def inspect (w l r : List Bool) (t : Nat) : String :=
  let showBits := fun bits : List Bool => String.mk (bits.map fun b => if b then '1' else '0')
  showBits (encoding.data w) ++ "," ++ showBits (decodeLeft t l) ++ "," ++
    showBits (decodeRight w.length t r)
def outputs : List String := [%s]
#eval IO.println (String.intercalate "\\n" outputs)
"""
args, expected = [], []
for i, w in enumerate(words(3)):
    c = fanout_code(len(w))
    t = c.width + 2*i + 1
    left, right = c.observe(w, t)
    args.append(f"inspect {bitlist(w)} {bitlist(left)} {bitlist(right)} {t}")
    expected.append(f"{c.encode(w).data},{w},{w}")
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=fanout % ",".join(args),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for value, want in zip(lean.stdout.splitlines(), expected, strict=True):
    if value != want:
        raise AssertionError(f"fanout disagreement: {value} != {want}")
print(f"Lean and Python agree on {len(args)} fanout seeds and both moving decoders")


registers = """
import Rule30
open Rule30

def showRow (e : Encoding) (w : List Bool) : String :=
  let showBits := fun bits : List Bool => String.mk (bits.map fun b => if b then '1' else '0')
  toString (e.start w) ++ "," ++ showBits (e.data w) ++ "," ++
    showBits e.left.bits ++ "," ++ showBits e.right.bits
def rows : List String := [%s]
#eval IO.println (String.intercalate "\\n" rows)
"""
args, expected = [], []
for g in range(16):
    ab = f"{g % 4:02b}"
    args.append(f"showRow (Register.encoder (fun _ => Register.instruction {g})) {bitlist(ab)}")
    expected.append(compile_gates(f"{g:x}", ab))
    w = "10101"
    args.append(f"showRow (Commands.encoding (Register.eval {g})) {bitlist(w)}")
    expected.append(compile_fold(g, w))
for w in ["00", "11", "100", "0101", "11110"]:
    args.append(f"showRow Nand.encoding {bitlist(w)}")
    expected.append(compile_nand(w))
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=registers % ",".join(args),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for actual, want in zip(lean.stdout.splitlines(), expected, strict=True):
    start, data, left, right = actual.split(",")
    if Row(data, int(start), left, right) != want:
        raise AssertionError(f"register encoding disagreement at {start}")
print(f"Lean and Python agree on {len(args)} complete register and command encodings")

# Compare the complete command words and register codes used on the website
# with the independently checked packed literals in the Lean certificates.
import clock4
import phase_latch
from relay import expand, packed

physical = []
for name, word in (("PhaseLatch.write", phase_latch.WRITE), ("PhaseLatch.read", phase_latch.READ),
                   ("ClockFour.read", clock4.READ), ("ClockFour.write", clock4.WRITE),
                   ("ClockFour.conditional", clock4.BRANCH)):
    physical.append((name+".toWord", expand(word)))
for c, (word, _) in enumerate(phase_latch.OPS.values()):
    physical.append((f"(PhaseLatch.token {c}).toWord", expand(word)))
for b in (0, 1):
    flag = str(bool(b)).lower()
    physical += [(f"PhaseLatch.reg {flag}", phase_latch.REG[b]),
                 (f"PhaseLatch.clock {flag}", phase_latch.CLOCK[b]),
                 (f"ClockFour.result {flag}", clock4.BIT[b])]
for q, bits in enumerate(clock4.CLOCK):
    physical.append((f"ClockFour.clock {q}", bits))
source = """
import Rule30.ClockFour
import Rule30.ClockLoop
open Rule30
def words : List Channel.Word := [%s]
#eval IO.println (String.intercalate "\\n" (words.map (fun w => s!"{w.len},{w.data}")))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"],
                      input=source % ",".join(name for name, _ in physical),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for row, (name, bits) in zip(lean.stdout.splitlines(), physical, strict=True):
    if row != f"{len(bits)},{packed(bits)}":
        raise AssertionError(f"clock packet disagreement for {name}")
print(f"Lean and the simulator agree on all {len(physical)} clock packets and register words")

# Check the actual packet order, including the two conjugations of a block.
import polynomial
source = r"""
import Rule30.Polynomial
open Rule30 Polynomial
def args : Inputs
  | 0 => [.pos, .neg, .dot]
  | 1 => [.neg]
  | _ => [.pos]
def expr : Expr := .add (.mul (.var 0) (.var 1)) (.neg (.var 2))
def text (e : Expr) := String.mk ((program args e).map (fun op => "ABMPN ".toList[op.val]!))
#eval IO.println (text expr ++ "\n" ++ text (squared expr))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
expr = polynomial.parse("x*y-z")
for raw, p in zip(lean.stdout.splitlines(), [expr, expr.squared()], strict=True):
    if raw != p.program(dict(x="+-.", y="-", z="+")):
        raise AssertionError("polynomial compiler disagreement")
print("Lean and Python agree on signed polynomial programs before and after squaring")


# Check the entire sparse tag packet order, including every tape residue,
# both wraparound phases and repeated terminators. These are data packets
# before the common threshold clock is installed.
import sparse_tag

samples = [*words(6)]
for line in ("U", "D", "E", "EU", "DE", "UDE", "DEEDUE", "DUUEU", "DUDDEUDDU"):
    samples.extend(sparse_tag.write(line) + "0"*i for i in range(14))
proof = r"""
import Rule30.SparseTagAlarm
open Rule30.SparseTag
def bits (w : String) : Bits := w.toList.map (· == '1')
def text (xs : Bits) : String := String.mk (xs.map fun b => if b then '1' else '0')
def sampleTapes : List String := [%s]
#eval IO.println (String.intercalate "\n" (sampleTapes.map fun w => text (data (bits w))))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"],
                      input=proof % ",".join(f'"{s}"' for s in samples),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for w, row in zip(samples, lean.stdout.splitlines(), strict=True):
    if row != sparse_tag.packets(w):
        raise AssertionError(f"sparse packet order on {w!r}")
print(f"Lean and Python agree on {len(samples)} sparse cyclic tag packet layouts")

import sparse_tag_frames as sparse_frames
import sparse_tag_shared as shared

proof = r"""
import Rule30.SparseTagConstruction
import Rule30.SparseTagShared
open Rule30.SparseTag
def bits (w : String) : Bits := w.toList.map (· == '1')
def text (xs : Bits) : String := String.mk (xs.map fun b => if b then '1' else '0')
def inputsHere : List String := [%s]
def checkHere (w : Bits) :=
  let n := w.length
  let f := stage w 2
  let cells := String.mk (f.cells.map fun a => match a with
    | some true => '1'
    | some false => '0'
    | none => '.')
  String.intercalate "," [toString (deadline n),toString (Preview.capacity w),
    text (Preview.packets w),toString (Preview.edge w), toString (Preview.age n 731),
    text (Archive.ahead (Archive.message w) 113),toString f.q.val,cells,
    toString (Shared.edge n),toString (Shared.age n 731),toString (Shared.length w),
    String.intercalate ";" ((Shared.plan w).map fun a => text a.word++":"++toString a.threshold),
    String.intercalate ";" ((List.range n).map fun i => toString (Shared.address n i))]
#eval IO.println (String.intercalate "\n" (inputsHere.map fun s => checkHere (bits s)))
"""
cases = [*words(4), *(sparse_tag.write(s) for s in ("E", "DE", "DUUE", "EUDE", "DUDDUDE"))]
lean = subprocess.run(["lake", "env", "lean", "--stdin"],
                      input=proof % ",".join(f'"{s}"' for s in cases),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for w, row in zip(cases, lean.stdout.splitlines(), strict=True):
    n = len(w)
    clock, k, packed, end, age, prefix, phase, cells, tip, later, cost, plan, sites = row.split(",")
    jobs = shared.plan(w)
    if (int(tip) != shared.edge(n) or int(later) != shared.age(n, 731) or
            int(cost)+68 != shared.prediction(jobs)[1] or
            plan != ";".join(f"{bits}:{threshold}" for bits, threshold in jobs) or
            sites != ";".join(str(shared.address(n, i)) for i in range(n))):
        raise AssertionError(f"shared physical inputs on {w!r}")
    observed = sparse_frames.stage(w, 2)
    if (int(clock) != sparse_tag.deadline(n) or
            int(k) != sparse_frames.capacity(n, len(sparse_tag.packets(w))) or
            packed != sparse_frames.packed(w) or int(end) != sparse_frames.edge(w) or
            int(age) != sparse_frames.age(n, 731) or
            sparse_frames.inverse(prefix, 113) != "1"+"".join("1"+b for b in w)+"0" or
            int(phase) != observed.phase or cells != observed.render(observed.width)):
        raise AssertionError(f"sparse frame layout on {w!r}")
print(f"Lean and Python agree on {len(cases)} sparse archives, shared packets, schedules and padded frames")
