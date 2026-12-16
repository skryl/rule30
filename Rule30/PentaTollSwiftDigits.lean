import Init

/-! Write each base-nine digit as 3 * tap + trit. The trit carries
a bit (0 or 1), or the end of a frame (2). A double end marks a root.
All lists of bits below are in chronological order. -/
namespace Rule30.Penta.Toll.Swift.Nine
set_option Elab.async false

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | d+1,j => bits d (j/9) ++ [decide (j%3=1)]

def distance : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,j => if j%3=2 then 0 else distance d (j/9)+1

def pack : List Bool → Nat
  | [] => 0
  | b::bs => 9*pack bs+b.toNat

theorem roundTrip (l : List Bool) : bits l.length (pack l)=l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,bits,pack,List.reverse_cons]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,
      show (9*pack l+0)/9=pack l by omega,show (9*pack l+1)/9=pack l by omega,
      show (9*pack l+0)%3=0 by omega,show (9*pack l+1)%3=1 by omega,ih] <;> rfl

theorem space (l : List Bool) : pack l < 9^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem shorter {d j : Nat} (h : distance (d+1) j≤d) :
    distance d j=distance (d+1) j := by
  induction d generalizing j with
  | zero => rw [distance];omega
  | succ d ih =>
    rw [distance] at h ⊢
    rw [distance.eq_2 j (d+1)]
    split
    · rfl
    rename_i e
    rw [if_neg e] at h
    rw [ih (by omega)]

/-- Dependence on only the last d base-nine digits. -/
def Local {α : Type} (d : Nat) (f : Nat → α) :=
  ∀ j i,f (j+9^d*i)=f j

namespace Local
variable {α : Type} {f : Nat → α} {d n : Nat}

theorem extend (h : Local d f) (l : d≤n) : Local n f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  intro j i
  rw [Nat.pow_add,Nat.mul_assoc,h]

theorem trim (h : Local d f) : Local (d+1) (fun j => f (j/9)) := by
  intro j i
  dsimp only
  rw [Nat.pow_succ,Nat.mul_comm (9^d),Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide),h]

theorem skip (h : Local d f) (m : Nat) :
    Local (d+m) (fun j => f (j/9^m)) := by
  intro j i
  dsimp only
  rw [Nat.pow_add,Nat.mul_comm (9^d),Nat.mul_assoc,Nat.add_mul_div_left _ _ (by
    exact Nat.pow_pos (by decide)),h]

theorem trit : Local 1 (fun j => j%3) := by intro j i;dsimp only;omega

theorem tap : Local 1 (fun j => j%9/3) := by intro j i;dsimp only;omega

theorem bitsLocal (d : Nat) : Local d (bits d) := by
  induction d with
  | zero => intro j i;rfl
  | succ d ih =>
    intro j i
    have a := ih.trim j i
    have b := trit.extend (show 1≤d+1 by omega) j i
    dsimp only at a b
    rw [bits,bits,a,b]

theorem distanceLocal (d : Nat) : Local d (distance d) := by
  induction d with
  | zero => intro j i;rfl
  | succ d ih =>
    intro j i
    have a := ih.trim j i
    have b := trit.extend (show 1≤d+1 by omega) j i
    dsimp only at a b
    rw [distance,distance,a,b]

end Local
end Rule30.Penta.Toll.Swift.Nine
