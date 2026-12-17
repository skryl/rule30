"""Compare the executable Lean encoders and detectors with the scalar simulator."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from research.general.rule30.rule30 import Row, latch_input, words
from research.general.counted.wire import encode as wire_input
from research.general.counter.fanout import code as fanout_code
from research.general.register.register import compile_gates, compile_fold, compile_nand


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
from research.general.clocks import clock4
from research.general.clocks import phase_latch
from research.general.packets.relay import expand, packed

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

# Two independent unary inputs, with arbitrary data to the right of the test.
from research.double.live.double_live import detector as live_detector, install as live_install

pairs = [(x, y, w) for x in range(4) for y in range(4) for w in (0, 1, 39)]
check_live = r"""
import Rule30.DoubleLiveEncoding
open Rule30.Double.Live
def digits (w : List Bool) : String := String.mk (w.map fun b => if b then '1' else '0')
def emit (p : Nat × Nat × Nat) : String :=
  let v := input p.1 p.2.1 p.2.2
  s!"{encoder.start v},{digits (encoder.data v)},{digits encoder.left.bits},{digits encoder.right.bits}"
def pairs : List (Nat × Nat × Nat) := [%s]
#eval IO.println (String.intercalate "\n" (pairs.map emit))
#eval IO.println (digits (detector false).pattern ++ "," ++ digits (detector true).pattern)
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"],
                      input=check_live % ",".join(str(p) for p in pairs),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
*rows, detectors = lean.stdout.splitlines()
for p, line in zip(pairs, rows, strict=True):
    start, data, left, right = line.split(",")
    if Row(data, int(start), left, right) != live_install(*p):
        raise AssertionError(f"unary counter encoding disagreement on {p}")
if detectors.split(",") != [live_detector(False), live_detector(True)]:
    raise AssertionError("unary counter detector disagreement")
print(f"Lean and Python agree on {len(pairs)} complete unary counter inputs and both halt words")

# The input itself contains a finite table and an entry point.
from research.two.program import two_program as tp

phase_cases = [(tp.EXAMPLE, q, x, y, w) for q, x, y, w in
               [(0, 0, 0, 0), (2, 0, 1, 3), (0, 2, 1, 7), (1, 1, 1, 138), (2, 6, 9, 1589)]]
phase_cases.append(((tp.Line(0, True, False, True),), 0, 1, 2, 9))
phase_source = r"""
import Rule30.TwoProgramInput
open Rule30 Rule30.Two.Program
def digits (w : List Bool) : String := String.mk (w.map fun b => if b then '1' else '0')
def emit (v : List Bool) : String :=
  s!"{encoder.start v},{digits (encoder.data v)},{digits encoder.left.bits},{digits encoder.right.bits}"
def words : List (List Bool) := [%s]
#eval IO.println (String.intercalate "\n" (words.map emit))
#eval IO.println (digits Double.Live.Route.alarm.pattern)
"""
codes = ",".join(bitlist(tp.encode(*c)) for c in phase_cases)
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=phase_source % codes,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
*rows, pattern = lean.stdout.splitlines()
for c, line in zip(phase_cases, rows, strict=True):
    start, data, left, right = line.split(",")
    if Row(data, int(start), left, right) != tp.install(*c):
        raise AssertionError(f"phase table encoding disagreement on {c}")
if pattern != tp.DETECTOR:
    raise AssertionError("phase table detector disagreement")
print(f"Lean and Python agree on {len(rows)} binary phase table programs and the shared halt word")

# The power-of-two machine keeps both raw operands separate.
from research.two.halve import two_halve as th

halve_cases = [(0, 0), (1, 1), (5, 3), (5, 4), (10, 8)]
halve_source = r"""
import Rule30.TwoHalveInput
open Rule30.Two.Halve
def digits (w : List Bool) : String := String.mk (w.map fun b => if b then '1' else '0')
def emit (p : Nat × Nat) : String :=
  let v := input p.1 p.2
  s!"{encoder.start v},{digits (encoder.data v)},{digits encoder.left.bits},{digits encoder.right.bits}"
def sizes : List (Nat × Nat) := [%s]
#eval IO.println (String.intercalate "\n" (sizes.map emit))
#eval IO.println (digits alarm.pattern)
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"],
                      input=halve_source % ",".join(map(str, halve_cases)), stdout=subprocess.PIPE,
                      text=True)
if lean.returncode:
    sys.exit(lean.stdout)
*rows, pattern = lean.stdout.splitlines()
for c, line in zip(halve_cases, rows, strict=True):
    start, data, left, right = line.split(",")
    if Row(data, int(start), left, right) != th.install(*c):
        raise AssertionError(f"halving machine encoding disagreement on {c}")
if pattern != th.WORD:
    raise AssertionError("halving machine detector disagreement")
print(f"Lean and Python agree on {len(rows)} halving machine inputs and the halt word")

# Check ROM order, the phase, and every bit of the resulting finite patch.
from research.two_ray.overview import two_ray_stored as stored
from research.two_ray.short import two_ray_short as short
from research.two_ray.overview.two_ray import State as RayState

stored_cases = [((("halt",),), RayState(0, 0, 0)),
                ((("incX", 0),), RayState(0, 0, 0)),
                ((("incX", 0),), RayState(0, 1, 1)),
                ((("decY", 0, 0),), RayState(0, 1, 0))]
stored_source = r"""
import Rule30.TwoRayShort
open Rule30.Two.Ray
def small (q : Rule30.Two.Instr (Label 0)) (x y : Nat) :=
  Stored.input (m:=0) (fun _ => q) ⟨0,x,y⟩
def records := [small .halt 0 0, small (.incX 0) 0 0, small (.incX 0) 1 1, small (.decY 0 0) 1 0]
def digits (w : List Bool) := String.mk (w.map fun b => if b then '1' else '0')
def emit (w : List Bool) :=
  s!"{digits w},{Fast.encoder.start w},{digits (Fast.encoder.data w)},{digits Fast.encoder.left.bits},{digits Fast.encoder.right.bits},{Field.encoder.start w},{digits (Field.encoder.data w)}"
#eval IO.println (String.intercalate "\n" (records.map emit))
#eval IO.println (digits (Stored.input (m:=1) (fun q => if q.val=0 then .decX 0 1 else .halt) ⟨0,1,1⟩))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=stored_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
*rows, multi = lean.stdout.splitlines()
for c, line in zip(stored_cases, rows, strict=True):
    w, start, data, left, right, short_start, short_data = line.split(",")
    record = stored.encode(*c)
    if tuple(map(int, w)) != record or Row(data, int(start), left, right) != stored.install(record):
        raise AssertionError(f"stored two-counter input disagreement on {c}")
    if Row(short_data, int(short_start)) != short.install(record):
        raise AssertionError(f"short two-counter input disagreement on {c}")
if tuple(map(int, multi)) != stored.encode((("decX", 0, 1), ("halt",)), RayState(0, 1, 1)):
    raise AssertionError("stored two-label input disagreement")
print(f"Lean and Python agree on {len(rows)} complete stored and shortened patch pairs and a two-label record")

# Finite multiply/divide compiler, including all jumps and command boundaries.
from research.two.quotient import two_quotient as tq
from research.two_ray.overview.two_ray import EXAMPLE

quotient_source = r"""
import Rule30.TwoPrimeSimulation
open Rule30 Rule30.Two
def p : Ray.Table 3 := fun q =>
  match q.val with
  | 0 => .decX 1 2
  | 1 => .incY 0
  | 2 => .decY 3 3
  | _ => .halt
def emit {k : Nat} : Instr (Fin k) → String
  | .incX q => s!"incX {q.val}"
  | .incY q => s!"incY {q.val}"
  | .decX a b => s!"decX {a.val} {b.val}"
  | .decY a b => s!"decY {a.val} {b.val}"
  | .halt => "halt"
def allOps := Prime.table (Quotient.finite 4) p
def startState : Ray.State 3 := ⟨0,2,1⟩
def display (i : Nat) : String :=
  let k := Prime.clock p startState i
  let v := iterateSource (Two.step allOps) (Prime.initial (Quotient.finite 4) p startState) k
  s!"{k} {v.pc.val} {v.x} {v.y}"
#eval IO.println (String.intercalate "\n" (List.ofFn fun i => emit (allOps i)))
#eval IO.println (String.intercalate "\n" ((List.range 7).map display))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=quotient_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
orders = tq.translate(EXAMPLE)
code, _ = tq.assemble(orders)
visits = list(tq.replay(orders, 0, tq.pack(2, 1), 10))
expected_rows = [" ".join(map(str, op)) for op in code]
expected_rows.extend(" ".join(map(str, (t, *s))) for t, _, _, s in visits)
if lean.stdout.splitlines() != expected_rows:
    raise AssertionError("arithmetic compiler or instruction boundary mismatch")
print(f"Lean and Python agree on {len(code)} arithmetic instructions and {len(visits)} visits")

# Compare the independent residue table, finite records, and infinite-prefix signals.
from research.two_six.overview import two_six as six

six_source = r"""
import Rule30.TwoSixLimit
open Rule30 Rule30.Two
def p : Ray.Table 3 := fun q =>
  match q.val with
  | 0 => .decX 1 2
  | 1 => .incY 0
  | 2 => .decY 3 3
  | _ => .halt
def start : Ray.State 3 := ⟨0,2,1⟩
def lineAt (i : Nat) : String :=
  match (Residue.compile p).lookup i with
  | none => "halt"
  | some line => s!"{line.a} {line.b}"
def textRow (xs : List Nat) := String.intercalate " " (xs.map toString)
def finiteAt (i : Nat) : String :=
  let v := iterateSource (Six.Finite.step p) (Six.Finite.initial start) i
  textRow (v.1.val :: v.2)
def signalAt (i : Nat) : String :=
  let w := iterateSource (Six.Signal.turn p) (Six.Signal.initial start) i
  textRow ((List.range 17).map fun j => match w j with
    | .inl q => 6+q.val
    | .inr d => d.val)
#eval IO.println (String.intercalate "\n" ((List.range 24).map lineAt))
#eval IO.println (String.intercalate "\n" ((List.range 7).map finiteAt))
#eval IO.println (String.intercalate "\n" ((List.range 7).map signalAt))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=six_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
six_start = RayState(0, 2, 1)
record = six.initial(EXAMPLE, six_start)
six_rows = ["halt" if row is None else " ".join(map(str, row)) for row in six.rows(EXAMPLE)]
for k in range(7):
    six_rows.append(" ".join(map(str, (record[0], *record[1]))))
    record = six.step(EXAMPLE, record)
six_rows.extend(" ".join(map(str, w)) for w in six.trace(EXAMPLE, six_start, 6))
if lean.stdout.splitlines() != six_rows:
    raise AssertionError("base-six residue rows, finite records or diagonal signals disagree")
print("Lean and Python agree on 24 residue rows, 7 finite records and 7 diagonal signals")

# Read actual Rule 30 bits from a full finite three-lane panel.
from research.two_six.tile import two_six_tile as tile

tile_source = r"""
import Rule30.TwoSixTileStep
open Rule30 Rule30.Two.Six Rule30.Two.Six.Tile
def sampleWord := input 2 1
def bitString (x : Row) :=
  String.mk ((List.range 360).map fun i : Nat => if x (-90+↑i) then '1' else '0')
def outputs (m : Mode) := String.intercalate " " ((collect (panel sampleWord) 4 m).map toString)
#eval IO.println (bitString (panel sampleWord))
#eval IO.println (String.intercalate "\n" ([.twice, .third, .triple, .half, .stay].map outputs))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=tile_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
digits = six.initial(EXAMPLE, RayState(0, 2, 1))[1]
panel = tile.panel(digits)
expected = ["".join(str(panel.at(i)) for i in range(panel.start, panel.stop))]
for mode in ("twice", "third", "triple", "half", "stay"):
    expected.append(" ".join(map(str, tile.collect(panel.run(7), len(digits), mode))))
if lean.stdout.splitlines() != expected:
    raise AssertionError("Rule 30 digit panel or seven-tick raw output disagrees")
print("Lean and Python agree on the 360-site operand panel and five seven-tick results")

# Compare every installed input bit, decision copy and output bit over a complete run.
from research.two_six.cell import two_six_cell as cell

cell_source = r"""
import Rule30.TwoSixCellRead
open Rule30 Rule30.Two
def p : Ray.Table 3 := fun q =>
  match q.val with
  | 0 => .decX 1 2
  | 1 => .incY 0
  | 2 => .decY 3 3
  | _ => .halt
def init : Ray.State 3 := ⟨0,2,1⟩
def bits (n : Nat) (f : Nat → Bool) :=
  String.mk ((List.range n).map fun i => if f i then '1' else '0')
def rowAt (i : Nat) : String :=
  let v := iterateSource (Six.Finite.step p) (Six.Finite.initial init) i
  let j : Six.Cell.Job 3 := ⟨p,v.1,v.2⟩
  String.intercalate " " [bits (17*j.count) (fun i => j.seed i),
    bits j.count (Six.Cell.pulse (run j.seed 1)), bits j.count (Six.Cell.read (run j.seed 8))]
#eval IO.println (String.intercalate "\n" ((List.range 7).map rowAt))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=cell_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
record = six.initial(EXAMPLE, RayState(0, 2, 1))
expected = []
for k in range(7):
    x = cell.install(EXAMPLE, record)
    f, y = x.tick(), x.run(8)
    expected.append(" ".join("".join(str(row.at(i)) for i in range(start, x.stop, step))
                             for row, start, step in [(x, 0, 1), (f, 11, 17), (y, 8, 17)]))
    record = cell.decode(y, len(EXAMPLE), len(record[1]))[1:]
if lean.stdout.splitlines() != expected:
    raise AssertionError("selected Rule 30 instruction, branch flag or output bit disagrees")
print("Lean and Python agree on all inputs, decision copies and results of 7 physical instructions")

# Check all serial pairs and compare those with raw Rule 30 samples of the
# separately implemented triangular loader. Neither implementation reads the
# test to choose which pairs to prepare.
from research.two_six.chain import two_six_chain as chain

chain_source = r"""
import Rule30.TwoSixChainSwitch
open Rule30 Rule30.Two
def p : Ray.Table 3 := fun q =>
  match q.val with
  | 0 => .decX 1 2
  | 1 => .incY 0
  | 2 => .decY 3 3
  | _ => .halt
def init : Ray.State 3 := ⟨0,2,1⟩
def rowAt (i : Nat) : String :=
  let v := iterateSource (Six.Finite.step p) (Six.Finite.initial init) i
  let j : Six.Cell.Job 3 := ⟨p,v.1,v.2⟩
  let emit := fun k =>
    let pair := Six.Chain.bus j k
    s!"{Six.Chain.word pair}/{(Six.Chain.pick pair j.answer).toNat}"
  String.intercalate " " ((List.range (Six.Chain.size j)).map emit)
#eval IO.println (String.intercalate "\n" ((List.range 7).map rowAt))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=chain_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
record = six.initial(EXAMPLE, RayState(0, 2, 1))
rows = []
for k in range(7):
    bits, n = chain.install(EXAMPLE, record)
    trace = tuple(chain.stream(bits, n))
    rows.append(" ".join(f"{chain.word(*pair)}/{b}" for pair, b in
                         zip(chain.bus(EXAMPLE, record), trace, strict=True)))
    record = chain.decode(trace, len(EXAMPLE))[1:]
if lean.stdout.splitlines() != rows:
    raise AssertionError("serial decision wiring or physical output disagrees")
print("Lean and Python agree on 7 serial buses and all their selected bits")

# Physical receiver through tick 13, including both polarities of the
# single-cell intervention. Check the lower prefix for a later false hit.
from research.two_six.alert import two_six_alert as alert

alert_source = r"""
import Rule30.TwoSixAlertLimit
open Rule30 Rule30.Two.Six.Chain Rule30.Two.Six.Chain.Alert
def bools := [false, true]
def casesA : List String :=
  bools.flatMap fun yes => bools.flatMap fun no =>
  [(false,false),(false,true),(true,false)].flatMap fun (a,b) => bools.map fun flip =>
  let c := (!(a || b)) ^^ flip
  let w := second (yes,no) a b c
  let hits := (List.range 13).filter fun t => decide (result (Packet.evolve w t) (18-t))
  s!"{Alert.word (yes,no) a b} {hits.map (· + 1)}"
#eval IO.println (String.intercalate "\n" casesA)
#eval IO.println Limit.bits
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=alert_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
rows = []
for yes in [0, 1]:
    for no in [0, 1]:
        for a, b in [(0, 0), (0, 1), (1, 0)]:
            for flip in [False, True]:
                bits = alert.header(yes, no, a, b)
                rows.append(f"{bits} {alert.probe(bits, 0, flip)[0]}")
example = (("decY", 1, 0), ("halt",))
bits, n = alert.install(example, six.initial(example, RayState(0, 0, 0)))
rows.append(str(bits >> (16*n+19-38)))
if lean.stdout.splitlines() != rows:
    raise AssertionError("stationary receiver, intervention, or later alarm certificate disagrees")
print("Lean and Python agree on 24 serial receiver cases and the tick-38 counterexample")

# Compare whole packed counter boards, including both zero tests and
# the state and output cells at the bridge. Then check three stored lanes.
from research.two.duplex import two_duplex as duplex
from research.two_six.rail import two_six_rail as rail

duplex_source = r"""
import Rule30.TwoDuplexPacked
import Rule30.TwoSixRailPacked
open Rule30 Rule30.Two
def rows : List String :=
  [false,true].flatMap fun c => [0,1,4,64].flatMap fun x => [0,1,16,63].map fun y =>
    let r := Duplex.bits c 4 4 x y
    let mid := Packet.evolve r 40
    let q := (Packet.evolve r 32).testBit 80
    let e := (Packet.evolve r 72).testBit 0
    s!"{r} {q.toNat} {(mid.testBit 68).toNat} {(mid.testBit 64).toNat} {e.toNat}"
#eval IO.println (String.intercalate "\n" rows)
def seed {m : Nat} (p : Ray.Table m) :=
  String.mk ((Six.Rail.Packed.patch (Six.Log.input p ⟨0,0,0⟩)).map fun b => if b then '1' else '0')
#eval IO.println (seed (m:=0) (fun _ => .halt))
#eval IO.println (seed (m:=1) (fun q => if q=0 then .decX 0 1 else .halt))
#eval IO.println (seed (m:=1) (fun q => if q=0 then .decY 0 1 else .halt))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=duplex_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
rows = []
for credit in (False, True):
    for x in (0, 1, 4, 64):
        for y in (0, 1, 16, 63):
            board = duplex.install(x, y, credit=credit, k=4, l=4)
            v = board.read()
            rows.append(f"{board.bits} {v.borrow} {v.report} {v.command} {v.rejected}")
for p in ((("halt",),), (("decX", 0, 1), ("halt",)), (("decY", 0, 1), ("halt",))):
    rows.append(rail.lane(rail.encode(p, rail.initial(p, RayState(0, 0, 0)))).data)
if lean.stdout.splitlines() != rows:
    raise AssertionError("two-counter handoff, input patch, or stored lane disagrees")
print("Lean and Python agree on 32 two-counter boards and 3 stored input lanes")

# Compare every command for both requests, including an unsimplified
# reachability formula. Also check the final five-state raw result.
from research.two.barrington import two_barrington as barrington
from research.two_feedback.five import two_feedback_five as five
from research.two_reach.overview import two_reach as reach
from research.double.live_grid.double_live_grid import Instruction

barrington_source = r"""
import Rule30.TwoBarringtonMachine
open Rule30 Rule30.Two Rule30.Two.Barrington
open Pulse.Five (Formula)
def line {α : Type} (f : Formula α) (v : α → Bool) (b : Bool) :=
  let w := commands f v b
  let text := String.mk (w.map fun c => if c then '1' else '0')
  s!"{text} {Feedback.Five.eval w 2} {deadline f}"
def e : Formula Bool := .both (.atom false) (.neg (.atom true))
def p : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
def vals := [false,true]
#eval IO.println (String.intercalate "\n" (vals.flatMap fun x => vals.flatMap fun y =>
  vals.map fun b => line e (fun u => if u then y else x) b))
#eval IO.println (line (Reach.formula (m:=1) 0 0) (Paths.read p 2 0) true)
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=barrington_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)


def five_line(f, read, request):
    w = tuple(barrington.commands(f, read, request))
    return f"{''.join(map(str, w))} {five.execute(w)} {barrington.deadline(f)}"


e = ("both", ("atom", 0), ("neg", ("atom", 1)))
rows = [five_line(e, (x, y).__getitem__, b) for x in range(2) for y in range(2) for b in range(2)]
p = (Instruction("decX", 0, 1), Instruction("halt"))
rows.append(five_line(reach.formula(2, 0, 0), lambda a: reach.read(p, 2, 0, a), True))
if lean.stdout.splitlines() != rows:
    raise AssertionError("width-five command, answer or uniform date disagrees")
print("Lean and Python agree on 9 complete width-five programs, answers and alarm dates")

# Compare signed Y-bank preimages with all four X-exit policies.
from research.two.duplex_signed import two_duplex_signed as signed

signed_source = r"""
import Rule30.TwoDuplexSignInput
open Rule30 Rule30.Two.Duplex Rule30.Two.Duplex.Signed
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm (time)
def bools := [false,true]
def casesS : List String :=
  bools.flatMap fun nz => bools.flatMap fun z =>
  [0,64].flatMap fun x => [0,1,63,64].map fun y =>
    let k := width x
    let l := width y
    let n := stages k l
    let ws := body (fun b => if b then z else nz) k l x y
    let r := packed ws ||| (3 <<< (16*n))
    let q := (Packet.evolve r (8*n)).testBit 0
    s!"{r} {site k l} {q.toNat} {time n}"
#eval IO.println (String.intercalate "\n" casesS)
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=signed_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
rows = []
for nz in (0, 1):
    for z in (0, 1):
        for x in (0, 64):
            for y in (0, 1, 63, 64):
                k, l = signed.width(x), signed.width(y)
                r = signed.load(tuple(signed.words(x, y, k, l, (nz, z))))
                n = k+2+l
                terminal = duplex.evolve(r, 8*n) & 1
                rows.append(f"{r} {200+signed.finish(n)-8*k} {terminal} {signed.finish(n)-8}")
if lean.stdout.splitlines() != rows:
    raise AssertionError("signed branch wiring, handoff, terminal, or detector date disagrees")
print("Lean and Python agree on 32 signed two-counter transfers and their detector dates")

# Test the disjoint-midpoint compiler on a path that consults both registers.
from research.two_reach.overview import two_reach_unique as unique
from research.double.live_grid.double_live_grid import State as GridState

unique_source = r"""
import Rule30.TwoReachUniqueMachine
open Rule30 Rule30.Two Rule30.Two.Reach.Unique
def prog : Ray.Table 2 := fun q => if q=0 then .decX 1 0 else if q=1 then .decY 0 2 else .halt
def line (x y : Nat) (b : Bool) :=
  let pins := Machine.pins (m:=2) 0 2
  let w := Board.word pins (Paths.read prog x y) b
  let text := String.mk (w.map fun c => if c then '1' else '0')
  s!"{text} {Feedback.Five.eval w 2} {Board.deadline pins}"
#eval IO.println (String.intercalate "\n" ([0,1].flatMap fun x => [0,1].flatMap fun y =>
  [false,true].map fun b => line x y b))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=unique_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
p = (Instruction("decX", 1, 0), Instruction("decY", 0, 2), Instruction("halt"))
rows = []
for x in range(2):
    for y in range(2):
        for b in range(2):
            w = tuple(unique.commands(p, GridState(0, x, y), 2, b))
            rows.append(f"{''.join(map(str, w))} {five.evaluate(w)} {unique.deadline(unique.plan(3, 0, 2))}")
if lean.stdout.splitlines() != rows:
    raise AssertionError("disjoint midpoint command, answer or date disagrees")
print("Lean and Python agree on all pins, results and dates for 8 two-step width-five programs")

# All 405 raw literal and terminal opcodes on a two-step countdown,
# plus the same compact layout under the envelope of remaining guards.
from research.two_reach.overview import two_reach_latch as latched
latch_source = r"""
import Rule30.TwoReachLatchInput
open Rule30 Rule30.Two Rule30.Two.Reach.Fast
def table : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
def line (b : Bool) (x : Nat) :=
  let u := script b table ⟨0,x,0⟩ 2
  let text := String.intercalate "," (u.map fun a => toString a.code)
  s!"{text} {deadline b (m:=1) 0 2}"
#eval IO.println (String.intercalate "\n" ([false,true].flatMap fun b =>
  [1,2].map fun x => line b x))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=latch_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
p = (Instruction("decX", 0, 1), Instruction("halt"))
rows = []
for b in (False, True):
    for x in (1, 2):
        u = latched.script(p, GridState(0, x, 0), 2, compact=b)
        rows.append(f"{','.join(map(str, u))} {latched.deadline(len(u))}")
if lean.stdout.splitlines() != rows:
    raise AssertionError("latched two-counter opcodes or uniform alarm date disagree")
print("Lean and Python agree on all 2,268 latched commands and 4 stationary alarm dates")

# The same left tape answers all horizons. Check the chronological test
# sequence, not just the final answer, on both sides of a register guard.
from research.two_reach.stream import two_reach_stream as streaming
stream_source = r"""
import Rule30.TwoReachLatchOrbit
open Rule30 Rule30.Two Rule30.Two.Reach.Fast.Stream
def program : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
def line (x : Nat) :=
  let u := (schedule program ⟨0,x,0⟩).word 4
  let ends := (List.range 5).map fun h => toString (count (m:=1) 0 h)
  s!"{String.intercalate "," (u.map fun a => toString a.code)} {String.intercalate "," ends}"
#eval IO.println (String.intercalate "\n" ([0,1,2,5].map line))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=stream_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
p = (Instruction("decX", 0, 1), Instruction("halt"))
rows = []
for x in (0, 1, 2, 5):
    u, ends = streaming.schedule(p, GridState(0, x, 0), 4)
    rows.append(f"{','.join(map(str, u))} {','.join(map(str, ends))}")
if lean.stdout.splitlines() != rows:
    raise AssertionError("first-halt stream or stage positions disagree")
print("Lean and Python agree on all 208 first-halt commands and 20 stage positions")

# Compare the physical words and cumulative times on the periodic-tail
# version, both at a late first-halt candidate and on empty stages.
from research.two_reach.sparse import two_reach_sparse as sp
sparse_source = r"""
import Rule30.TwoReachSparseAlarm
open Rule30 Rule30.Two Rule30.Two.Reach.Fast.Sparse
def p : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
def line (x : Nat) :=
  let s : Ray.State 1 := ⟨0,x,0⟩
  let code := (guide p s 8).tape.map toString
  let ends := (List.range 8).map fun i => toString (tick s (i+1))
  s!"{String.intercalate "," code} {String.intercalate "," ends}"
#eval IO.println (String.intercalate "\n" ([0,1,5].map line))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=sparse_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
p = (Instruction("decX", 0, 1), Instruction("halt"))
rows = []
for x in (0, 1, 5):
    u, ends = sp.schedule(p, GridState(0, x, 0), 8)
    rows.append(f"{','.join(map(str, u))} {','.join(str(13*k) for k in ends)}")
if lean.stdout.splitlines() != rows:
    raise AssertionError("periodic-tail commands or stage ticks disagree")
print("Lean and Python agree on the once-only detector programs and all 24 stage boundaries")

# Compare every installed bit of both complete fixed-tail rows.
from research.two.column import two_column as station
column_source = r"""
import Rule30.TwoColumnTrial
open Rule30 Rule30.Two.Column
def line (b : Bool) :=
  let u := fun k : Nat => Trial.mk (k != 1) true true b true
  let data := Stream.encode.data (bits (wire u) 39)
  String.join (data.map fun x => if x then "1" else "0")
#eval IO.println (String.intercalate "\n" ([false,true].map line))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=column_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
rows = []
for bit in (False, True):
    trials = (station.Trial(i != 1, True, True, bit, True) for i in range(3))
    rows.append(station.prescribe(station.wire(trials)).data)
if lean.stdout.splitlines() != rows:
    raise AssertionError("stationary time-column compiler disagreement")
print("Lean and Python agree on all 314 installed stationary detector input bits")

# Include the complete installation code for the sharp two-label cutoff.
from research.two.column_machine import two_column_machine as column_machine
column_program = r"""
import Rule30.TwoColumnTwinRead
open Rule30 Rule30.Two Rule30.Two.Column.Path
def p : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
def line (x : Nat) :=
  String.join ((Twin.program p ⟨0,x,0⟩).map fun b => if b then "1" else "0")
#eval IO.println (String.intercalate "\n" ([0,1,2,3].map line))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=column_program,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
program = (Instruction("decX", 0, 1), Instruction("halt"))
traces = [column_machine.wire(column_machine.pair_schedule(
    program, GridState(0, x, 0))[0]) for x in range(4)]
if lean.stdout.splitlines() != traces:
    raise AssertionError("stationary machine trial disagreement")
print("Lean and Python agree on every tick of four complete two-label schedules")

# Check the actual packet order, including the two conjugations of a block.
from research.general.polynomials import polynomial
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
from research.general.sparse_tag import sparse_tag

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

from research.general.sparse_tag_frames import sparse_tag_frames as sparse_frames
from research.general.sparse_tag_shared import sparse_tag_shared as shared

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
