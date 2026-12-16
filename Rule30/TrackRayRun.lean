import Rule30.TrackRayHead

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program}

theorem growth (c : CTS.Config P) (j : Nat) :
    launch j c.tape+2^j ≤ launch (j+3) (CTS.next c).tape := by
  cases c with
  | mk i tape =>
    cases tape with
    | nil =>
      change launch j []+2^j≤launch (j+3) []
      rw [Queue.vacant,Queue.vacant,Nat.pow_add,show (2:Nat)^3=8 by decide];omega
    | cons b v =>
      rw [advancePhase]
      change launch j (b::v)+2^j≤launch (j+3) (v++_)
      rw [Queue.added,←Queue.pop j b v]
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      apply Nat.add_le_add_left
      unfold Queue.skip;split <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _

theorem extend (c : CTS.Config P) (j k : Nat) :
    launch j c.tape+k ≤ launch (j+3*k) (iterateSource CTS.next c k).tape := by
  induction k generalizing j c with
  | zero => simp [iterateSource]
  | succ k ih =>
    have g := growth c j
    have l := Nat.two_pow_pos j
    have z := ih (CTS.next c) (j+3)
    rw [iterateSource,show j+3*(k+1)=j+3+3*k by omega]
    omega

def command (P : CTS.Program) (u : Word) (k : Nat) :=
  (iterateSource CTS.next (CTS.initial P u) k).tape

theorem all {u : Word} {k : Nat} {b : Bool} {v : Word} (g : command P u k=b::v) :
    ∃t,k≤t ∧ epoch u+t=launch (3*k) (b::v) ∧
      Test u (t+2^(3*k)) (3*k) b ∧ Test u (t+3*2^(3*k)) (3*k) (!b) := by
  have z := extend (CTS.initial P u) 0 k
  rw [Nat.zero_add] at z
  change epoch u+k≤launch (3*k) (command P u k) at z
  rw [g] at z
  let t := launch (3*k) (b::v)-epoch u
  have y : epoch u+t=launch (3*k) (b::v) :=
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) z)
  exact ⟨t,by omega,y,dual y⟩

end Rule30.TrackRay
