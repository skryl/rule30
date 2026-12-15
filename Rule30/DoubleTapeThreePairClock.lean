import Rule30.DoubleTapeThreePairWord

/-! Two copies of key 1 mark each boundary. At the end, two
copies of key 2 erase the trit into state 1 before the stock tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

abbrev Gates := Nat → Dispatch
abbrev Flags := Nat → Bool

def atKey (g : Gates) (x y : Flags) (i : Nat) :=
  cell (first (g i) (x i)) (middle (g i) (y i)) (last (g i) (x i))

def stream (g : Gates) (x y : Flags) (n : Nat) : Script := fun i =>
  if i<23*n then atKey g x y (i/23) (i%23)
  else if i<23*n+2 then 1 else if i<23*n+4 then 2 else 1

variable {g : Gates} {x y : Flags} {n j i t : Nat} {q : State}

theorem pos (h : i<n) (r : Nat) (hr : r<23) :
    stream g x y n (23*i+r)=atKey g x y i r := by
  rw [stream,if_pos (by omega),show (23*i+r)/23=i by omega,show (23*i+r)%23=r by omega]

theorem marker (g : Gates) (x y : Flags) (n i : Nat) (h : i<23*n+4) :
    (stream g x y n i=1 ∧ stream g x y n (i+1)=1) ↔ i%23=0 := by
  by_cases b : i<23*n
  · by_cases z : i%23=22
    · rw [stream,if_pos b,z]
      exact iff_of_false (fun u => edge _ _ _ u.1) (by omega)
    rw [stream,stream,if_pos b,if_pos (by omega),
      show (i+1)/23=i/23 by omega,show (i+1)%23=i%23+1 by omega]
    exact marked _ _ _ _ (by omega)
  rw [stream,stream,if_neg b,if_neg (by omega : ¬i+1<23*n)]
  by_cases a : i=23*n
  · rw [if_pos (by omega),if_pos (by omega)]
    exact iff_of_true ⟨rfl,rfl⟩ (by omega)
  refine iff_of_false ?_ (by omega)
  rintro ⟨v,w⟩
  by_cases c : i<23*n+2
  · rw [if_neg (by omega),if_pos (by omega)] at w
    contradiction
  rw [if_neg c,if_pos h] at v
  contradiction

theorem state_at (g : Gates) (x y : Flags) (q : State) (le : i≤n) :
    state (stream g x y n) q (23*i)=eval (tables g x y) q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,move _ _ _ _ _ (pos (g:=g) (x:=x) (y:=y) (by omega : i<n)),ih (by omega)]
    rfl

theorem stop (g : Gates) (x y : Flags) (n : Nat) :
    stream g x y n (23*n+4)=1 := by
  rw [stream,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem park (g : Gates) (x y : Flags) (q : State) (n : Nat) :
    state (stream g x y n) q (23*n+4)=1 := by
  have e (i : Nat) (lo : 23*n+2≤i) (hi : i<23*n+4) :
      stream g x y n i=2 := by
    rw [stream,if_neg (by omega),if_neg (by omega),if_pos hi]
  rw [state,state,e _ (by omega) (by omega),e _ (by omega) (by omega)]
  exact (show ∀ r : State, next 2 (next 2 r)=1 by decide) _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
