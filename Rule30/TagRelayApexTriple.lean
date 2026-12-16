import Rule30.TagRelayApexTripleZero
import Rule30.TagRelayApexTripleOne
import Rule30.TagRelayApexTriplePair
import Rule30.TagRelayApexStream
import Rule30.HiddenTileIvyTape
import Rule30.WatchHeadCanalMeterThirteenCycle

/-! The three commands of the Twin NOR source on every binary triple.
The register labels rotate with the cursor. Each phase table covers the
complete orbit of all eight inputs, including the four-symbol tape 0101. -/
namespace Rule30.TagRelay.Apex.Triple
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open Ivy.Fifo (Word takeOne line)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

abbrev Mark := Fin 8
abbrev source := Cycle.program
def bits (s : String) : Word := s.toList.map (· == '1')
def inputs (m : Mark) : Word := [m.val.testBit 0,m.val.testBit 1,m.val.testBit 2]
def entry (m : Mark) : Nibble := [14,7,4,10,1,3,9,15][m.val]!

/-- A dash marks an unreachable state, a blank string the empty queue. -/
def name (k : Nat) (i : Nibble) : String :=
  if k%3=0 then
    ["1","001","11","101","010","","0","100","-","011","110","01","-","0101","000","111"][i.val]!
  else if k%3=1 then
    ["0","-","000","1","11","","110","101","-","00","010","-","10","-","100","01"][i.val]!
  else
    ["11","-","001","-","10","","-","011","0","1","101","00","-","-","01","-"][i.val]!

def tape (k : Nat) (i : Nibble) := bits (name k i)
def allowed (k : Nat) (i : Nibble) := name k i ≠ "-"
def reaches (m : Mark) (n : Nat) := line source (inputs m) n
def spins : Nat := 7
def visit : Nat := 17294
def step (k : Nat) : Finish :=
  if k%3=0 then Zero.finish else if k%3=1 then One.finish else Pair.finish
def program : Stream.Program := fun k => (step k).command spins
def row (m : Mark) := Stream.input program (entry m)
def position (m : Mark) (n : Nat) := Stream.state program (entry m) n
def move (k : Nat) (i : Nibble) := (program k).state i

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem same (k : Nat) : step (k+3)=step k := by
  unfold step; rw [Nat.add_mod_right]

theorem reduceName (k : Nat) : name (k%3)=name k := by unfold name;rw [Nat.mod_mod]

theorem legal (m : Mark) : allowed 0 (entry m) ∧ tape 0 (entry m)=inputs m := by
  unfold allowed;decide +revert +kernel

theorem unique (k : Nat) (i j : Nibble) (g : allowed k i) (h : allowed k j) :
    tape k i=tape k j ↔ i=j := by
  have tab : ∀r : Fin 3,∀a b : Nibble,allowed r.val a → allowed r.val b →
      (tape r.val a=tape r.val b ↔ a=b) := by unfold allowed;decide +kernel
  have e := tab ⟨k%3,by omega⟩ i j
  dsimp only [allowed,tape] at e
  rw [reduceName] at e
  exact e g h

theorem allowedStep (k : Nat) (i : Nibble) (g : allowed k i) :
    allowed (k+1) (move k i) ∧
      tape (k+1) (move k i)=takeOne (Ivy.Fifo.table source k) (tape k i) := by
  have tab : ∀r : Fin 3,∀v : Nibble,allowed r.val v →
      allowed (r.val+1) (move r.val v) ∧
        tape (r.val+1) (move r.val v)=takeOne (Ivy.Fifo.table source r.val) (tape r.val v) := by
    unfold allowed
    decide +kernel
  have m : move (k%3)=move k := by unfold move program step;rw [Nat.mod_mod]
  have c : Ivy.Fifo.cursor source (k%3)=Ivy.Fifo.cursor source k := Fin.ext (Nat.mod_mod _ _)
  have a : name (k%3+1)=name (k+1) := by
    unfold name
    rw [show (k%3+1)%3=(k+1)%3 by omega]
  have h := tab ⟨k%3,by omega⟩ i
  dsimp only [allowed,tape] at h
  rw [reduceName,m,a,Ivy.Fifo.table,c] at h
  exact h g

theorem next (m : Mark) (n : Nat) : position m (n+1)=move n (position m n) := rfl

theorem correct (m : Mark) (n : Nat) :
    allowed n (position m n) ∧ tape n (position m n)=reaches m n := by
  induction n with
  | zero => exact legal m
  | succ n ih =>
    rw [next]
    have h := allowedStep n _ ih.1
    refine ⟨h.1,?_⟩
    rw [h.2,ih.2,reaches,reaches,Ivy.Fifo.tick]

theorem empty (m : Mark) (n : Nat) : position m n=5 ↔ reaches m n=[] := by
  have e : name n 5="" := by unfold name;split <;> first | rfl | split <;> rfl
  have v : allowed n 5 := by unfold allowed;rw [e];decide
  rw [←(correct m n).2,←unique n _ _ (correct m n).1 v,show tape n 5=[] by rw [tape,e];rfl]

theorem clock (n : Nat) : Stream.clock program n=visit*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

def Prepared (x : Row) (m : Mark) := Ready x (Stream.tape program 0) (entry m)

theorem loaded (m : Mark) : Prepared (row m) m := placed _ _

theorem ready {x : Row} {m : Mark} (g : Prepared x m) (n : Nat) :
    Ready (run x (visit*n)) ((step n).issue spins (Stream.tape program (n+1))) (position m n) := by
  rw [←clock]
  exact ⟨(Stream.resume g n).base.trans (Stream.installed program n),(Stream.resume g n).word⟩

theorem execute {x : Row} {m : Mark} (g : Prepared x m) (n : Nat) :
    ∃i, Ready (run x (visit*n)) (Stream.tape program n) i ∧ tape n i=reaches m n := by
  rw [←clock]
  exact ⟨_,Stream.resume g n,(correct m n).2⟩

end Rule30.TagRelay.Apex.Triple
