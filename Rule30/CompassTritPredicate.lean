import Rule30.CompassTritMerge

/-!
For each fixed predicate on the current rank alone there exists a
finite decision procedure for eventual acceptance. The choice of
constant is nonuniform in the predicate. The theorem does not
apply to a detector depending on the original input, a growing
observer state or an absolute laboratory location.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label)

def hits (p : Nat → Bool) (n : Nat) := ∃ i, p (label n i)=true

def cofinal (p : Nat → Bool) := ∀ j, ∃ t, j≤t ∧ p (label 0 t)=true

def test (p : Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => p n
  | b+1 => test p n b || p (label n (b+1))

def checker (p : Nat → Bool) (cut : Option Nat) (n : Nat) :=
  match cut with
  | none => true
  | some m => test p n (bound n m)

theorem checked (p : Nat → Bool) (n b : Nat) :
    test p n b=true ↔ ∃ i, i≤b ∧ p (label n i)=true := by
  induction b with
  | zero => simp [test,Sweep.base]
  | succ b ih =>
    rw [test,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,u⟩|v)
      · exact ⟨i,by omega,u⟩
      exact ⟨_,Nat.le_refl _,v⟩
    rintro ⟨i,h,u⟩
    by_cases a : i=b+1
    · exact .inr (by rw [←a];exact u)
    exact .inl ⟨i,by omega,u⟩

theorem all {p : Nat → Bool} (h : cofinal p) (n : Nat) : hits p n := by
  obtain ⟨i,j,_,_,f⟩ := coalesce n 0
  obtain ⟨t,a,v⟩ := h j
  exact ⟨i+(t-j),by rw [f,Nat.add_sub_of_le a];exact v⟩

theorem quiet {p : Nat → Bool} {m : Nat} (h : ¬hits p m) (n : Nat) :
    test p n (bound n m)=true ↔ hits p n := by
  rw [checked]
  constructor
  · rintro ⟨i,_,u⟩;exact ⟨i,u⟩
  rintro ⟨t,u⟩
  obtain ⟨i,j,a,_,f⟩ := coalesce n m
  by_cases b : t<i
  · exact ⟨t,by omega,u⟩
  have e := f (t-i)
  rw [Nat.add_sub_of_le (by omega)] at e
  exact False.elim (h ⟨_,e ▸ u⟩)

theorem fixedPredicate (p : Nat → Bool) :
    ∃ cut : Option Nat, ∀ n, checker p cut n=true ↔ hits p n := by
  by_cases h : cofinal p
  · exact ⟨none,fun n => ⟨fun _ => all h n,fun _ => rfl⟩⟩
  have z : ∃ j, ¬hits p (label 0 j) := by
    apply Classical.byContradiction
    intro g
    apply h
    intro j
    have a : hits p (label 0 j) := Classical.byContradiction (fun s => g ⟨j,s⟩)
    obtain ⟨t,v⟩ := a
    exact ⟨j+t,by omega,by rw [Sweep.plus];exact v⟩
  obtain ⟨j,v⟩ := z
  exact ⟨some (label 0 j),quiet v⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
