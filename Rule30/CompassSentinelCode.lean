import Rule30.CompassSealBounds

/-!
Extend a marked cyclic program with a self-replacing sentinel.
A bit b is stored as b0. The sentinel has one at its second
position and zero everywhere else in a full program cycle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Bell (emit)
open Seal (state)

def encode : Word → Word
  | [] => []
  | b::w => b::false::encode w

theorem size (w : Word) : (encode w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons a u ih => simp [encode,ih];omega

theorem join (u v : Word) : encode (u++v)=encode u++encode v := by
  induction u with
  | nil => rfl
  | cons b w ih => simp [encode,ih]

variable (p : Target)

def pad := 2*p.prog.size-2

def flag : Word := false::true::List.replicate (pad p) false

def load (w : Word) := encode w++flag p

theorem total : pad p+2=2*p.prog.size := by
  have := p.prog.positive
  unfold pad;omega

theorem count : (flag p).length=2*p.prog.size := by
  simp [flag];exact total p

def rule (i : Fin (2*p.prog.size)) :=
  if i.val%2=0 then encode (p.prog.rules ⟨i.val/2,by omega⟩) else flag p

def target : Target where
  prog := ⟨2*p.prog.size,by have := p.prog.positive;omega,rule p⟩
  mark := ⟨2*p.mark.val,by change 2*p.mark.val<2*p.prog.size;omega⟩
  width := 2*(p.width+p.prog.size)
  expands := by have := p.expands;omega
  fits := by
    intro i
    change (rule p i).length≤_
    rw [rule]
    split
    · rw [size]; have := p.fits ⟨i.val/2,by omega⟩;omega
    rw [count];omega

theorem doubled (j : Nat) :
    (Bell.phase (target p) (2*j)).val=2*(Bell.phase p j).val :=
  Nat.mul_mod_mul_left _ _ _

theorem between (j : Nat) :
    (Bell.phase (target p) (2*j+1)).val=2*(Bell.phase p j).val+1 := by
  rw [←Bell.rotation,doubled]
  exact Nat.mod_eq_of_lt (show 2*(Bell.phase p j).val+1<2*p.prog.size by omega)

theorem pair (j : Nat) (b : Bool) :
    emit (target p) (2*j) b=encode (emit p j b) := by
  cases b with
  | false => rfl
  | true =>
    change rule p (Bell.phase (target p) (2*j))=encode (p.prog.rules (Bell.phase p j))
    rw [rule,if_pos (by rw [doubled];omega)]
    congr 2
    apply Fin.ext
    dsimp
    rw [doubled];omega

theorem replenish (j : Nat) :
    emit (target p) (2*j+1) true=flag p := by
  change rule p (Bell.phase (target p) (2*j+1))=flag p
  rw [rule,if_neg (by rw [between];omega)]

theorem half (j : Nat) :
    Bell.phase (target p) (2*j)= (target p).mark ↔ Bell.phase p j=p.mark := by
  rw [Fin.ext_iff,Fin.ext_iff,doubled]
  change 2*(Bell.phase p j).val=2*p.mark.val ↔ _
  omega

theorem odd (j : Nat) :
    Bell.phase (target p) (2*j+1)≠(target p).mark := by
  rw [Ne,Fin.ext_iff,between]
  change ¬2*(Bell.phase p j).val+1=2*p.mark.val
  omega

end Rule30.Rotor.Front.Pair.Compass.Sentinel
