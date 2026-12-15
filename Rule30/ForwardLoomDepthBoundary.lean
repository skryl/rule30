import Rule30.ForwardLoomDepthResult

/-! There is exactly one circumstance in which any command
can be parsed at this strobe. It is the true tie, at the first
marked command just reached through all the preceding passes. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (m n : Nat) (b : Bool)

theorem identity :
    raw m n b=raw (middle m n) (middle m n) true ↔ m=n ∧ b=true := by
  constructor
  · intro h
    have e := congrArg decode h
    rw [decoded,decoded] at e
    have l := Duel.value m n
    rw [e,Duel.value] at l
    have g : m=n := by omega
    subst n
    rw [center] at h
    have a := (source m m b).mp (by rw [h,source];simp)
    exact ⟨rfl,a.resolve_left (by simp)⟩
  rintro ⟨rfl,rfl⟩
  rw [center]

theorem parse (i : Nat) (v : Bits) :
    let c := clock m n b
    c.parse (c.row (age (middle m n))) (3*i) v=true ↔
      (m=n ∧ b=true) ∧ i=index m ∧ v=payload m true := by
  dsimp only
  have e := (clock m n b).isolated (w:=raw m n b) (j:=index (middle m n)) rfl
    (arrival (middle m n))
    (by rw [length];unfold index;have := (lower (middle m n)).1;omega)
    (by rw [length];unfold index;have := ceiling m n;have := (lower (middle m n)).1;omega)
    i v
  rw [e,identity]
  by_cases h : m=n
  · subst n
    rw [center]
  simp [h]

theorem current :
    let c := clock m m true
    c.parse (c.row (age m)) (address m) (payload m true)=true := by
  have h := (parse m m true (index m) (payload m true)).mpr ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  rw [center] at h
  exact h

end Rule30.SparseTag.Depth
