import Rule30.DoubleTapeThreeShortWord

/-! Eleven commands per dispatch with the same terminal erasure as
PairTest. The auxiliary table also defines the continuation past a hit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
set_option Elab.async false

open PairTest (Gates Flags)

def tables (g : Gates) (x y : Flags) : Program :=
  fun i => merge (g i) (x i) (y i)

def atKey (g : Gates) (x y : Flags) (i : Nat) :=
  cell (g i) (x i) (y i)

def stream (g : Gates) (x y : Flags) (n : Nat) : Script := fun i =>
  if i<11*n then atKey g x y (i/11) (i%11)
  else if i<11*n+2 then 1 else if i<11*n+4 then 2 else 1

variable {g : Gates} {x y : Flags} {n j i t : Nat} {q : State}

theorem pos (h : i<n) (r : Nat) (hr : r<11) :
    stream g x y n (11*i+r)=atKey g x y i r := by
  rw [stream,if_pos (by omega),show (11*i+r)/11=i by omega,show (11*i+r)%11=r by omega]

theorem marker (g : Gates) (x y : Flags) (n i : Nat) (h : i<11*n+4) :
    (stream g x y n i=1 ∧ stream g x y n (i+1)=1) ↔ i%11=0 := by
  by_cases b : i<11*n
  · by_cases z : i%11=10
    · rw [stream,if_pos b,z]
      exact iff_of_false (fun u => edge _ _ _ u.1) (by omega)
    rw [stream,stream,if_pos b,if_pos (by omega),
      show (i+1)/11=i/11 by omega,show (i+1)%11=i%11+1 by omega]
    exact marked _ _ _ _ (by omega)
  rw [stream,stream,if_neg b,if_neg (by omega : ¬i+1<11*n)]
  by_cases a : i=11*n
  · rw [if_pos (by omega),if_pos (by omega)]
    exact iff_of_true ⟨rfl,rfl⟩ (by omega)
  refine iff_of_false ?_ (by omega)
  rintro ⟨v,w⟩
  by_cases c : i<11*n+2
  · rw [if_neg (by omega),if_pos (by omega)] at w
    contradiction
  rw [if_neg c,if_pos h] at v
  contradiction

theorem state_at (g : Gates) (x y : Flags) (q : State) (le : i≤n) :
    state (stream g x y n) q (11*i)=eval (tables g x y) q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,move _ _ _ _ _ (pos (g:=g) (x:=x) (y:=y) (by omega : i<n)),ih (by omega)]
    rfl

theorem stop (g : Gates) (x y : Flags) (n : Nat) :
    stream g x y n (11*n+4)=1 := by
  rw [stream,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem park (g : Gates) (x y : Flags) (q : State) (n : Nat) :
    state (stream g x y n) q (11*n+4)=1 := by
  have e (i : Nat) (lo : 11*n+2≤i) (hi : i<11*n+4) :
      stream g x y n i=2 := by
    rw [stream,if_neg (by omega),if_neg (by omega),if_pos hi]
  rw [state,state,e _ (by omega) (by omega),e _ (by omega) (by omega)]
  exact (show ∀ r : State, next 2 (next 2 r)=1 by decide) _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
