import Rule30.TwoProbeWallExact
import Rule30.DoubleRelayBobbinUniversal
import Rule30.TwoCM

/-! A single finite interpreter, with an input-dependent initial marker. -/
namespace Rule30.Two.ProbeWall
open Rule30.DoubleRelay.Bobbin
set_option Elab.async false

def number : Rate → Nat
  | .boot => 0
  | .raiseX => 1
  | .raiseY => 2
  | .keep => 3
  | .lowerX => 4
  | .lowerY => 5

theorem small (d : Rate) : number d < 6 := by cases d <;> decide

theorem distinct {d e : Rate} (h : number d=number e) : d=e := by
  cases d <;> cases e <;> first | rfl | contradiction

def index {Q : Type} : Mode Q → Q × Fin 12
  | .down q d => (q,⟨number d,Nat.lt_trans (small d) (by decide)⟩)
  | .up q r => (q,⟨6+r.val,by omega⟩)

theorem finite {Q : Type} {a b : Mode Q} (h : index a=index b) : a=b := by
  cases a <;> cases b <;> simp only [index,Prod.mk.injEq,Fin.mk.injEq] at h
  · rw [h.1,distinct h.2]
  · rename_i q d q' r
    have := small d
    omega
  · rename_i q r q' d
    have := small d
    omega
  · rw [h.1,show _ = _ from Fin.ext (Nat.add_left_cancel h.2)]

theorem states : Universal.size*12=8628 := by rw [Universal.size_eq]

def start := origin Universal.entry

def alarm (z : Nat) := Stops (walk Universal.program (2^z)) start

theorem fixed (z : Nat) : alarm z ↔
    Halts (step Universal.program) (stopped Universal.program) ⟨Universal.entry,z,0⟩ := by
  simpa only [alarm,start,Nat.pow_zero,Nat.mul_one] using
    exactStop Universal.program ⟨Universal.entry,z,0⟩

def input (p : CM.Table) (s : CM.State) := Universal.number (CM.program p) (CM.start p s)

theorem detector (p : CM.Table) (s : CM.State) :
    alarm (input p s) ↔ CM.Terminates p s := by
  rw [fixed,input,Universal.fixed,CM.correct,CM.partialRun]

end Rule30.Two.ProbeWall
