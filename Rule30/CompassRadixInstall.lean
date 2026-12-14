import Rule30.CompassRadixTransition

/-!
Compile a finite sequence of digit maxima and a natural number
into a rank. Unspecified later blocks use their full width, so
there is no fixed upper limit on the represented number.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

abbrev Program := List Nat

def top (w : Nat) (p : Program) :=
  match p with
  | [] => max 1 w
  | m :: _ => min m w

theorem fits {w : Nat} (a : 0<w) (p : Program) : top w p≤w := by
  cases p <;> simp [top,a] <;> omega

theorem smaller {w c : Nat} {p : Program} (a : ¬(p=[] ∧ c=0)) :
    p.tail.length+c/(top w p+1)<p.length+c := by
  cases p with
  | nil =>
    simp only [List.tail_nil,List.length_nil,Nat.zero_add,top]
    exact Nat.div_lt_self (by simp at a;omega) (by omega)
  | cons m t =>
    have u := Nat.div_le_self c (top w (m::t)+1)
    simp only [List.tail_cons,List.length_cons];omega

def rank (w : Nat) (p : Program) (c : Nat) : Nat :=
  if p=[] ∧ c=0 then 0 else
    let m := top w p
    block w m (c%(m+1)) (rank (w+1) p.tail (c/(m+1)))
termination_by p.length+c
decreasing_by apply smaller;assumption

theorem opened {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    let m := top w p
    rank w p c=block w m (c%(m+1)) (rank (w+1) p.tail (c/(m+1))) := by
  rw [rank]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp only [top,Nat.max_eq_right a,Nat.zero_mod,Nat.zero_div,List.tail_nil]
    rw [rank,if_pos (by simp),width]
  rfl

theorem splitDigit {w d : Nat} (a : 0<w) (p : Program) (b : d≤top w p) (h : Nat) :
    rank w p ((top w p+1)*h+d)=block w (top w p) d (rank (w+1) p.tail h) := by
  rw [opened a]
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega),Nat.add_zero h]

theorem tailRank {w : Nat} (a : 0<w) (p : Program) (c : Nat) :
    rank w p c >>> (w+1)=rank (w+1) p.tail (c/(top w p+1)) := by
  rw [opened a]
  exact above (fits a p) _ _

end Rule30.Rotor.Front.Pair.Compass.Radix
