import Rule30.LampStopMeterIntersectAlarm

/-!
Binary relations on a fixed alphabet. Each row of the first stream
selects one of m possible letters. The second stream is an arbitrary
table of m bits per row, installed without access to these selectors.
The first hit and its precise time are physical. Neither input must
know the other's value or the position of the first hit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Intersect
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

namespace Table

variable {w : Nat} {α : Type} {u : Nat → Fin (w+1)} {v : Nat → α}
variable {f : Nat → Fin (w+1) → α → Bool}

def select (u : Nat → Fin (w+1)) : Bits :=
  fun i => decide ((u (i/(w+1))).val = i%(w+1))

def data (f : Nat → Fin (w+1) → α → Bool) (v : Nat → α) : Bits :=
  fun i => f (i/(w+1)) ⟨i%(w+1),Nat.mod_lt _ (by omega)⟩ (v (i/(w+1)))

def put (u : Nat → Fin (w+1)) (v : Nat → α) (f : Nat → Fin (w+1) → α → Bool) :=
  board (select u) (data f v)

def index (u : Nat → Fin (w+1)) (k : Nat) := (w+1)*k+(u k).val

theorem divmod (u : Nat → Fin (w+1)) (k : Nat) :
    index u k/(w+1)=k ∧ index u k%(w+1)=(u k).val := by
  unfold index
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (u k).isLt,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (u k).isLt]
  exact ⟨rfl,rfl⟩

theorem rowAt {i : Nat} (a : select u i=true) :
    i=index u (i/(w+1)) := by
  simp [select] at a
  rw [index,a]
  exact (Nat.div_add_mod _ _).symm

theorem pair (u : Nat → Fin (w+1)) (v : Nat → α) (f : Nat → Fin (w+1) → α → Bool) (k : Nat) :
    select u (index u k)=true ∧ data f v (index u k)=f k (u k) (v k) := by
  obtain ⟨h,g⟩ := divmod u k
  simp only [select,data,h,g,decide_true]
  exact ⟨True.intro,True.intro⟩

theorem hit (u : Nat → Fin (w+1)) (v : Nat → α) (f : Nat → Fin (w+1) → α → Bool) :
    (∃t,Signal (put u v f) t false) ↔ ∃k,f k (u k) (v k)=true := by
  rw [put,code]
  constructor
  · rintro ⟨i,a,b⟩
    have h := (pair u v f (i/(w+1))).2
    rw [←rowAt a] at h
    exact ⟨_,h.symm.trans b⟩
  rintro ⟨k,e⟩
  obtain ⟨h,g⟩ := pair u v f k
  exact ⟨_,h,g.trans e⟩

theorem earliest (h : f k (u k) (v k)=true) (g : ∀j<k,f j (u j) (v j)=false) :
    First (put u v f) (date (index u k)) false := by
  apply report
  constructor
  · obtain ⟨a,b⟩ := pair u v f k
    rw [a,b,h]
    rfl
  intro i l
  cases a : select u i
  · rfl
  have e := rowAt a
  have q : i/(w+1)<k := by
    have m : i/(w+1)≤k := by
      rw [Nat.div_le_iff_le_mul (by omega),Nat.mul_comm]
      unfold index at l
      have t := (u k).isLt
      omega
    exact Nat.lt_of_le_of_ne m fun z => by rw [z] at e;omega
  have r := (pair u v f _).2.trans (g _ q)
  rw [←e] at r
  rw [r]
  rfl

end Table

end Field.Machine.Finite.Beacon.Intersect

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
