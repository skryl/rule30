import Rule30.CompassQueueFlareRetryVeto

/-! The last twenty cells through the rightmost one allow
input recovery at every tick. The finite lookup uses neither
the original input nor the elapsed time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Decode
open Watched.Control.Motion.Vault.Ray (walk hop)
open Fast (Top)
open Prefix (End)
open Ruler (frame)
open Center.Reverse (word)

def seed (a b : Bool) := fuel a b>>>17
def label (y : Nat) : Option (Bool × Bool) :=
  if y=seed false false then some (false,false) else
  if y=seed false true then some (false,true) else
  if y=seed true false then some (true,false) else
  if y=seed true true then some (true,true) else none

def lookup : Nat → Nat → Option (Bool × Bool)
  | 0,_ => none
  | k+1,y => match label y with
    | none => lookup k (hop y)
    | some z => some z

def check (a b : Bool) : Nat → Nat → Bool
  | 0,y => y==seed a b
  | k+1,y => (label y==none || label y==some (a,b)) && check a b k (hop y)

variable (a b : Bool)

theorem sound {y k : Nat} (h : check a b k y=true) :
    walk y k=seed a b ∧
      ∀ i<k,label (walk y i)=none ∨ label (walk y i)=some (a,b) := by
  induction k generalizing y with
  | zero =>
    rw [check,beq_iff_eq] at h
    exact ⟨h,by intro i l;omega⟩
  | succ k ih =>
    rw [check,Bool.and_eq_true,Bool.or_eq_true_iff,beq_iff_eq,beq_iff_eq] at h
    obtain ⟨q,f⟩ := ih h.2
    have p (i : Nat) : walk y (i+1)=walk (hop y) i := by
      rw [Nat.add_comm,Beacon.add];rfl
    refine ⟨(p k).trans q,?_⟩
    intro i g
    cases i with
    | zero => exact h.1
    | succ i => rw [p];exact f i (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem tested : check a b 512 (seed a b)=true := by
  cases a <;> cases b <;> decide +kernel

theorem reduced (t : Nat) : walk (seed a b) t=walk (seed a b) (t%512) := by
  have v := (sound a b (tested a b)).1
  have m (n : Nat) : walk (seed a b) (512*n)=seed a b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,Beacon.add,ih,v]
  conv => lhs;rw [←Nat.div_add_mod t 512,Beacon.add,m]

theorem decode (t : Nat) : lookup 512 (walk (seed a b) t)=some (a,b) := by
  have f (k j : Nat) (l : j≤512) (e : 512<j+k) :
      lookup k (walk (seed a b) j)=some (a,b) := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      rw [lookup]
      by_cases h : j=512
      · rw [h,(sound a b (tested a b)).1,show label (seed a b)=some (a,b) by
          cases a <;> cases b <;> decide]
      rcases (sound a b (tested a b)).2 j (by omega) with u|u
      · rw [u]
        exact ih (j+1) (by omega) (by omega)
      rw [u]
  rw [reduced]
  by_cases g : t%512=0
  · rw [g,walk,lookup,show label (seed a b)=some (a,b) by cases a <;> cases b <;> decide]
  exact f _ _ (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Decode
