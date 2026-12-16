import Rule30.TrackNeedleRecord

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

def First (f : Nat → Prop) (b t : Nat) := b≤t ∧ f t ∧ ∀s,b≤s → s<t → ¬f s

theorem First.unique {f : Nat → Prop} {b t s : Nat} (a : First f b t) (e : First f b s) :
    t=s := by
  rcases Nat.lt_trichotomy t s with g|g|g
  · exact False.elim (e.2.2 _ a.1 g a.2.1)
  · exact g
  exact False.elim (a.2.2 _ e.1 g e.2.1)

theorem thin {s r : Nat} (p : 2^r<2*s) (b : s<2^r) :
    ¬∃k,s=2^k := by
  rintro ⟨k,rfl⟩
  rcases Nat.lt_or_ge k r with y|y
  · have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show k+1≤r from y)
    rw [Nat.pow_succ] at a;omega
  have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) y
  omega

variable {u : Word} (h : u≠[]) {b t r : Nat}

include h in
theorem nextRecord (p : 2^r<2*(epoch u+b)) (a : epoch u+b≤2^r) (e : epoch u+t=2^r) :
    First (Record (reading u)) b t := by
  refine ⟨by omega,newRecord h e,?_⟩
  intro s l g z
  exact thin (s:=epoch u+s) (r:=r) (by omega) (by omega) ((exactRecord h).mp z)

include h in
theorem twice (e : epoch u+t=2^r) :
    First (Record (reading u)) (t+1) (t+2^r) := by
  have a := Nat.two_pow_pos r
  apply nextRecord h (r:=r+1) <;> rw [Nat.pow_succ] <;> omega

include h in
theorem empty (j : Nat) (v : Word) (e : epoch u+t=launch j v) :
    Record (reading u) t ↔ v=[] := by
  rw [exactRecord h,e]
  cases v with
  | nil => exact iff_of_true ⟨j,Queue.vacant _⟩ rfl
  | cons c v =>
    exact iff_of_false (thin (full ..).1 (strict ..)) (by simp)

end Rule30.TrackNeedle
