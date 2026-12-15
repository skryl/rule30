import Rule30.CompassSealLegal

/-!
A marked cyclic tag program writes a reserved physical tape
word. Ordinary data bits become b000. The flag is 0110. Each
of the two active auxiliary phases reproduces the entire flag.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)

abbrev Cell := Option Bool
abbrev Tape := List Cell

def flag : Word := [false,true,true,false]

def letter : Cell → Word
  | none => flag
  | some b => [b,false,false,false]

def render : Tape → Word
  | [] => []
  | b::u => letter b++render u

def plain (w : Word) : Tape := w.map some

def encode (w : Word) := render (plain w)

theorem join (u v : Tape) : render (u++v)=render u++render v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,render,render,ih,List.append_assoc]

theorem length (u : Tape) : (render u).length=4*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : (letter a).length=4 := by cases a <;> rfl
    rw [render,List.length_append,h,ih,List.length_cons];omega

theorem size (w : Word) : (encode w).length=4*w.length := by
  simp [encode,length,plain]

theorem first (b : Bool) (w : Word) :
    encode (b::w)=b::false::false::false::encode w := rfl

variable (p : Target)

def rule (i : Fin (4*p.prog.size)) :=
  if i.val%4=0 then
    if i.val=4*p.mark.val then flag else encode (p.prog.rules ⟨i.val/4,by omega⟩)
  else if i.val%4=3 then [] else flag

def target : Target where
  prog := ⟨4*p.prog.size,by have := p.prog.positive;omega,rule p⟩
  mark := ⟨4*p.mark.val,by change 4*p.mark.val<4*p.prog.size;omega⟩
  width := 4*p.width
  expands := by have := p.expands;omega
  fits := by
    intro i
    change (rule p i).length≤_
    have h : flag.length=4 := rfl
    have a := p.expands
    rw [rule]
    split
    · split
      · omega
      rw [size]; have := p.fits ⟨i.val/4,by omega⟩;omega
    split
    · simp
    omega

def active (j : Nat) (b : Bool) : Tape :=
  if b then
    if Bell.phase p j=p.mark then [none] else plain (p.prog.rules (Bell.phase p j))
  else []

def write (j : Nat) : Cell → Tape
  | none => [none,none]
  | some b => active p j b

theorem rotated (j d : Nat) (h : d<4) :
    (Bell.phase (target p) (4*j+d)).val=4*(Bell.phase p j).val+d := by
  change (4*j+d)%(4*p.prog.size)=_
  rw [←Nat.mod_add_mod,Nat.mul_mod_mul_left]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt j p.prog.positive;omega)

theorem scaled (j : Nat) :
    (Bell.phase (target p) (4*j)).val=4*(Bell.phase p j).val :=
  Nat.mul_mod_mul_left _ _ _

theorem aux (j d : Nat) (h : d=1 ∨ d=2) :
    Bell.emit (target p) (4*j+d) true=flag := by
  change rule p (Bell.phase (target p) (4*j+d))=flag
  rw [rule,if_neg (by rw [rotated _ _ _ (by omega)];omega),
    if_neg (by rw [rotated _ _ _ (by omega)];omega)]

theorem main (j : Nat) (b : Bool) :
    Bell.emit (target p) (4*j) b=render (active p j b) := by
  cases b with
  | false => rfl
  | true =>
    change rule p (Bell.phase (target p) (4*j))=render (active p j true)
    rw [rule,if_pos (by rw [scaled];omega),active,if_pos rfl]
    by_cases e : Bell.phase p j=p.mark
    · rw [if_pos (by rw [scaled,e]),if_pos e];rfl
    have f : (Bell.phase p j).val≠p.mark.val := fun h => e (Fin.ext h)
    rw [if_neg (by rw [scaled];omega),if_neg e]
    unfold encode
    congr 3
    apply Fin.ext
    dsimp
    rw [scaled];omega

end Rule30.Rotor.Front.Pair.Compass.Siren
