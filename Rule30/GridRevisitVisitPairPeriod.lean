import Rule30.GridRevisitVisitPairLane

/-!
The 40-ray source orbit closes after 131,072 clock pulses. Check the rotation by applying 64 pulses to each packed lane. A final 30 pulses and eight individual ticks align with the instruction trigger.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace PairRegister

set_option exponentiation.threshold 24576

def batch (p : Nat) : Nat → Nat
  | 0 => page p
  | j+1 => driveMany history (batch p j)

def turn (p : Nat) := ((page p) >>> 42) ||| (block (page (p+1)) 0 <<< 21462)
def sheet (j : Nat) := j/512%4
def idx (j : Nat) := Dispatch.index j
def point (j : Nat) := sample40 (page (sheet j)) (idx j)

theorem sweep (p : Fin 4) : batch p 64=turn p := by
  revert p
  decide +kernel

private theorem table (p : Fin 4) : ∀i : Fin 512,
    block (page p) i=sample40 (page p) i <<< 2 ∧
    block (turn p) i=block (page (if i.val=511 then p.val+1 else p.val)) (idx (i.val+1)) := by
  revert p
  decide +kernel

theorem begins (j : Nat) : block (page (sheet j)) (idx j)=point j <<< 2 :=
  (table ⟨sheet j,by unfold sheet;omega⟩ (idx j)).1

theorem rolled (j : Nat) : block (turn (sheet j)) (idx j)=point (j+1) <<< 2 := by
  rw [(table ⟨sheet j,by unfold sheet;omega⟩ _).2,←begins]
  have x : idx ((idx j).val+1)=idx (j+1) := by
    apply Fin.ext;unfold idx Dispatch.index;simp only;omega
  have f : (if (idx j).val=511 then sheet j+1 else sheet j)%4=sheet (j+1)%4 := by
    unfold idx Dispatch.index sheet;simp only;split <;> omega
  have e (s t : Nat) (h : s%4=t%4) : page s=page t := by unfold page delta;rw [h]
  rw [x]
  exact congrArg (fun w => block w (idx (j+1))) (e _ _ f)

def Low (x : Tape) (v : Nat) := ∀j<40,x j=v.testBit j

variable {x : Tape} {v w : Nat} {i : Fin 512}

theorem restore (p : block w i=v <<< 2) (h : Low x v) : Lane w i x := by
  intro j l
  rw [fromBlock p l]
  match j with
  | 0 | 1 => rfl
  | j+2 => rw [pad,Nat.add_sub_cancel,h j (by omega),decide_eq_true (by omega : j+2≥2)];rfl

theorem extract (p : block w i=v <<< 2) (h : Lane w i x) : Low x v := by
  intro j l
  have r := h (j+2) (by omega)
  rw [fromBlock p (by omega),Nat.add_sub_cancel,decide_eq_true (by omega : j+2≥2),
    Bool.true_and] at r
  exact r.symm

theorem movement {p : Nat} (h : Lane (page p) i x) (j : Nat) :
    Lane (batch p j) i (fillTrace (stack j) x) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show stack (j+1)=history++stack j from rfl,fill_append]
    exact ih.all history

theorem strip64 (j : Nat) : Low (side 3 true (64*j)) (point j) := by
  induction j with
  | zero =>
    have e : ∀r : Fin 40,Visit.seed 3 true r=(point 0).testBit r.val := by decide +kernel
    exact fun r l => e ⟨r,l⟩
  | succ j ih =>
    have e := movement (restore (begins j) ih) 64
    rw [show batch (sheet j) 64=turn (sheet j) from sweep ⟨sheet j,by unfold sheet;omega⟩,add] at e
    rw [Nat.mul_succ]
    exact extract (rolled j) e

end PairRegister

end Rule30.Grid.Revisit.Visit
