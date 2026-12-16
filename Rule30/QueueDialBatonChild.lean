import Rule30.QueueDialBatonBank

/-! An active child differs from its parent's exiting phase by a displacement fixed entirely by the child position and payload. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}

def adjust (P : Tape) : Nat → Digit
  | 0 => 0
  | 1 => 3
  | 2 => 0
  | k+3 => P[k]?.getD 0

def count (P : Tape) := 3+P.length
def distance (P : Tape) (j i : Nat) := count P*j+i
def visit (P : Tape) (S j i : Nat) := S+distance P j i

theorem affine (P : Tape) (S j i : Nat) :
    visit P S j i=S+(3+P.length)*j+i := by unfold visit distance count;omega

theorem active (z : Slot) (s : Digit) (i : Nat)
    (h : (Rail.children P s z)[i]?=some (some r)) :
    i<count P ∧ r=Rail.after s z+adjust P i := by
  have l : i<count P := by
    have g : i<(Rail.children P s z).length := by
      apply Nat.lt_of_not_ge;intro e
      rw [List.getElem?_eq_none (by omega)] at h;contradiction
    rw [Rail.count] at g
    unfold count;omega
  refine ⟨l,?_⟩
  cases i with
  | zero =>
    change some (Rail.child (Rail.held z 0) s)=some (some r) at h
    rw [adjust]
    exact (by intro z;cases z <;> decide +revert +kernel : ∀z:Slot,∀s r:Digit,
      some (Rail.child (Rail.held z 0) s)=some (some r) → r=Rail.after s z+0) _ _ _ h
  | succ i =>
    cases i with
    | zero =>
      change some (Rail.child (Rail.held z 1) s)=some (some r) at h
      rw [adjust]
      exact (by intro z;cases z <;> decide +revert +kernel : ∀z:Slot,∀s r:Digit,
        some (Rail.child (Rail.held z 1) s)=some (some r) → r=Rail.after s z+3) _ _ _ h
    | succ i =>
      cases i with
      | zero =>
        change some (Rail.child (Rail.held z 2) (s+Rail.bumps z))=some (some r) at h
        rw [adjust]
        exact (by intro z;cases z <;> decide +revert +kernel : ∀z:Slot,∀s r:Digit,
          some (Rail.child (Rail.held z 2) (s+Rail.bumps z))=some (some r) →
          r=Rail.after s z+0) _ _ _ h
      | succ k =>
        have e : k<P.length := by unfold count at l;omega
        change (Rail.payload P (Rail.held z 4) (Rail.after s z))[k]?=some (some r) at h
        rw [Rail.payload,List.getElem?_map,List.getElem?_eq_getElem e] at h
        change some (Rail.child _ (Rail.after s z+P[k]))=some (some r) at h
        rw [Rail.child] at h
        rw [adjust,List.getElem?_eq_getElem e]
        split at h
        · exact (Option.some.inj (Option.some.inj h)).symm
        simp at h

def settled (P : Tape) (B : Tape) :=
  ∀s:Digit,Five.eval (Cord.input P B) s=s

theorem settledNeutral (P B : Tape) (h : ∀r∈B,r≠1 ∧ r≠3) : settled P B := by
  unfold settled
  induction B with
  | nil => intro; rfl
  | cons v w ih =>
    intro s
    have f := h v (by simp)
    have g : Rail.after s (some v)=s := by
      rw [(Rail.done P s v).2,Penta.next,if_neg f.1,if_neg f.2]
    rw [Cord.input,List.map_cons,Rail.head,Five.compose,Rail.phase,g]
    exact ih (fun r l => h _ (List.mem_cons_of_mem _ l)) s

theorem cancel (P A B : Tape) (h : settled P A) (g : settled P B) : settled P (A++B) := by
  intro s
  have f : Cord.input P (A++B)=Cord.input P A++Cord.input P B := by
    simp only [Cord.input,Rail.commands,Rail.weave,List.map_append,List.flatMap_append]
  rw [f,Five.compose,h s,g s]

end Rule30.Penta.Dial.Baton
