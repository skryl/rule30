import Rule30.CompassTritPad

/-!
Every nonnegative integer has an effective valid rank. The suffix
is prepared independently for each ternary digit. Fixed payload
bits of the physical board are independent of the entire number.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit

def pair (v : Nat) := if v=2 then 3 else v
def push (n v : Nat) := 2*align n (pair v)+(decide (v=2)).toNat

theorem more {n v : Nat} (h : valid n) (r : v<3) :
    valid (push n v) ∧ code (push n v)=3*code n+v := by
  have e := aligned n (pair v) (by unfold pair;split <;> omega)
  obtain ⟨a,b⟩ := same h (pair v)
  have g : push n v/2=align n (pair v) := by
    unfold push
    cases decide (v=2) <;> simp <;> omega
  rw [good,split,g,and_iff_left a,b]
  have l : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases l with z|z|z <;> rw [emit] <;>
    have t : push n v%8=if v=0 then 0 else if v=1 then 2 else 7 := by
      simp [push,pair,z] at e ⊢ <;> omega
  all_goals rw [t];simp [z]

def pack (x : Nat) : Nat :=
  if x=0 then 0 else push (pack (x/3)) (x%3)
termination_by x
decreasing_by omega

theorem unpack (x : Nat) : valid (pack x) ∧ code (pack x)=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [pack]
    by_cases a : x=0
    · rw [a,if_pos rfl];exact initial
    rw [if_neg a]
    obtain ⟨p,q⟩ := ih (x/3) (by omega)
    obtain ⟨v,w⟩ := more p (by omega : x%3<3)
    exact ⟨v,by rw [w,q];omega⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
