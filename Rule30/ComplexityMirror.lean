import Rule30.ComplexityReflect

/-!
Ordinary single-cell output, conditional on a physical Mirror. The last
readout is the established nondestructive positive-counter probe.
-/
namespace Rule30.Complexity.Switch
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Actions (Cell)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
set_option Elab.async false
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.TwentyThree.ArrayBit.Parallel.Field
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Cmd

namespace Mirror
variable {cap : Nat} (m : Mirror cap)

def script (w : Network) := Switch.install w

def initial (w : Network) : Tape := Rec.concat (2884:Nat).testBit 12
  (m.install (script w) (Weight.Op.read.load (fun _=>false)))

def time (w : Network) := m.later (script w)+192
def site (w : Network) : Int := ↑(m.time w) - ↑(12+m.total (script w)+265:Nat)

theorem start (w : Network) : Weight.State (m.initial w) 12 0 2 := by
  have h : Future (2884:Nat).testBit 12 (pattern 2) := by unfold Future;decide +kernel
  refine ⟨rfl,⟨Race.Guard.agree (by decide) h ?_⟩⟩
  intro i l
  change (2884:Nat).testBit i=m.initial w i
  rw [initial,Rec.concat,if_pos l]

theorem physical (w : Network) (h : (script w).length≤cap) :
    Rule30.run (RingScan.row (m.initial w)) (m.time w) (m.site w)=decide (0<path w 0) := by
  have e : drop (m.initial w) 12=m.install (script w) (Weight.Op.read.load (fun _=>false)) :=
    Rec.tail _ _ _
  have h' : ((2,0) : Reg).2+(script w).length≤cap := by simpa using h
  obtain ⟨p,q⟩ := m.runs (script w) (by decide) h' (m.start w) e (starts w)
  have a := (Weight.read (by omega) p q).1
  rw [←steps_add,←run_eq] at a
  simpa only [atTime,Cascade.frame,Int.zero_add,site,time] using a

theorem first (w : Network) (n : Nat) (l : ∀p∈w,p.1<n) :
    (script w).length≤3+w.length*(76+6*n) := by
  rw [script,Switch.install,List.length_append]
  exact Nat.add_le_add_left (cost w n l) 3

theorem costOne (c : Cmd) : m.elapsed c≤9144+m.ticks ∧ m.span c≤12940+m.width := by
  cases c with
  | reflect => simp [elapsed,span]
  | physical p =>
    cases p <;> simp [elapsed,span,Weight.Op.cost,Weight.Op.width] <;> omega

theorem resources (v : Code) :
    m.later v≤v.length*(9144+m.ticks) ∧ m.total v≤v.length*(12940+m.width) := by
  induction v with
  | nil => simp [later,total]
  | cons c v ih =>
    have e := m.costOne c
    rw [List.length_cons,Nat.succ_mul v.length,Nat.succ_mul v.length]
    change m.elapsed c+m.later v≤_ ∧ m.span c+m.total v≤_
    omega

def clipped (w : Network) : Row := fun z =>
  if m.site w-↑(m.time w)≤z ∧ z≤m.site w+↑(m.time w)
  then RingScan.row (m.initial w) z else false

theorem bounded (w : Network) (n : Nat) (l : ∀p∈w,p.1<n)
    (h : 3+w.length*(76+6*n)≤cap) :
    m.time w≤cap*(9144+m.ticks)+192 ∧
    Rule30.run (m.clipped w) (m.time w) (m.site w)=decide (0<path w 0) := by
  have c := Nat.le_trans (first w n l) h
  refine ⟨Nat.add_le_add_right (Nat.le_trans (m.resources (script w)).1
    (Nat.mul_le_mul_right _ c)) 192,?_⟩
  rw [←m.physical w c]
  exact light_cone (fun _ e f => if_pos ⟨e,f⟩)

end Mirror
end Rule30.Complexity.Switch
