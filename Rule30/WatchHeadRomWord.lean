import Rule30.WatchHeadRomEncode

/-!
Five-bit queue symbols with a one-symbol lookahead. The terminal
digit is 14. Each nonempty launch is a positive odd multiple of
the scale. Modulo fifteen the leading one cycles through four
distinct labels. Zeros occupy two others. The empty word has
residue zero independently of the launch scale.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)

def digit (b : Bool) (next : Option Bool) : Nat :=
  (match next with
  | none => 26
  | some false => 6
  | some true => 10) - 2*b.toNat

def body : Word → Nat
  | [] => 14
  | b::w => digit b w.head?+32*body w

def scale (j : Nat) := 2^(5*j)
def launch (j : Nat) (w : Word) := scale j*(body w+1)
def row (d : Deck) (j : Nat) (w : Word) := live d (launch j w)
def cost (j : Nat) (b : Bool) (w : Word) := scale j*(31-digit b w.head?)

theorem digits (b : Bool) (h : Option Bool) : digit b h≤26 ∧ digit b h%2=0 := by
  cases h with
  | none => cases b <;> decide
  | some u => cases b <;> cases u <;> decide

theorem bounds (w : Word) : 14≤body w ∧ body w%2=0 ∧ body w<scale (w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have := digits b w.head?
    rw [body,List.length_cons,scale,Nat.mul_succ,Nat.pow_add]
    unfold scale at ih
    omega

theorem positive (j : Nat) : 0<scale j := Nat.two_pow_pos _

theorem grow (j : Nat) : scale (j+1)=scale j*32 := by
  rw [scale,scale,Nat.mul_succ,Nat.pow_add]

theorem popRank (j : Nat) (b : Bool) (w : Word) :
    0<cost j b w ∧ cost j b w≤scale (j+1) ∧
      launch j (b::w)+cost j b w=launch (j+1) w := by
  have z := digits b w.head?
  rw [launch,body,cost,launch,grow,←Nat.mul_add,Nat.mul_assoc]
  refine ⟨Nat.mul_pos (positive _) (by omega),Nat.mul_le_mul_left _ (by omega),?_⟩
  congr 1
  omega

def baseLabel : Option Bool → Nat
  | none => 14
  | some false => 9
  | some true => 7

def label (j : Nat) (h : Option Bool) := scale (j%4)*(baseLabel h+1)%15

theorem headRank (w : Word) : body w%15=baseLabel w.head? := by
  have z (b : Bool) (h : Option Bool) :
      (digit b h+32*baseLabel h)%15=baseLabel (some b) := by
    cases h with
    | none => cases b <;> decide
    | some u => cases b <;> cases u <;> decide
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [body,List.head?_cons,←z b w.head?,←ih]
    omega

theorem wrap (j : Nat) : scale j%15=scale (j%4)%15 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j<4
    · rw [Nat.mod_eq_of_lt h]
    have u := ih (j-4) (by omega)
    rw [show j=j-4+4 by omega,grow,grow,grow,grow,show (j-4+4)%4=(j-4)%4 by omega]
    omega

theorem residue (j : Nat) (w : Word) : launch j w%15=label j w.head? := by
  rw [launch,label,Nat.mul_mod,wrap,show (body w+1)%15=(baseLabel w.head?+1)%15 by
    rw [←headRank];omega,←Nat.mul_mod]

end Rule30.HeadRom
