import Rule30.CompassSirenWrite

/-!
A second realization of the Siren alphabet. Data use 001b and
a generated control uses 1110. The first two slots copy a control.
The high third slot is inert. The fourth reads the old data bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Siren (Cell Tape plain active)

def flag : Word := [true,true,true,false]

def letter : Cell → Word
  | none => flag
  | some b => [false,false,true,b]

def render : Tape → Word
  | [] => []
  | b::u => letter b++render u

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
    encode (b::w)=false::false::true::b::encode w := rfl

variable (p : Target)

def rule (i : Fin (4*p.prog.size)) :=
  if i.val%4<2 then flag
  else if i.val%4=2 then []
  else if i.val=4*p.mark.val+3 then flag
  else encode (p.prog.rules ⟨i.val/4,by omega⟩)

def target : Target where
  prog := ⟨4*p.prog.size,by have := p.prog.positive;omega,rule p⟩
  mark := ⟨4*p.mark.val+3,by change 4*p.mark.val+3<4*p.prog.size;omega⟩
  width := 4*p.width
  expands := by have := p.expands;omega
  fits := by
    intro i
    change (rule p i).length≤_
    have h : flag.length=4 := rfl
    have a := p.expands
    unfold rule
    split
    · omega
    split
    · simp
    split
    · omega
    rw [size]
    have := p.fits ⟨i.val/4,by omega⟩
    omega

theorem rotated (j d : Nat) (h : d<4) :
    (Bell.phase (target p) (4*j+d)).val=4*(Bell.phase p j).val+d :=
  Siren.rotated p j d h

theorem aux (j d : Nat) (h : d<2) :
    Bell.emit (target p) (4*j+d) true=flag := by
  change rule p (Bell.phase (target p) (4*j+d))=flag
  rw [rule,if_pos (by rw [rotated _ _ _ (by omega)];omega)]

theorem inert (j : Nat) : Bell.emit (target p) (4*j+2) true=[] := by
  change rule p (Bell.phase (target p) (4*j+2))=[]
  rw [rule,if_neg (by rw [rotated _ _ _ (by omega)];omega),
    if_pos (by rw [rotated _ _ _ (by omega)];omega)]

theorem data (j : Nat) (b : Bool) :
    Bell.emit (target p) (4*j+3) b=render (active p j b) := by
  cases b with
  | false => rfl
  | true =>
    change rule p (Bell.phase (target p) (4*j+3))=render (active p j true)
    have e := rotated p j 3 (by decide)
    rw [rule,if_neg (by omega),if_neg (by omega),active,if_pos rfl]
    by_cases h : Bell.phase p j=p.mark
    · rw [if_pos (by rw [e,h]),if_pos h];rfl
    have f : (Bell.phase p j).val≠p.mark.val := fun q => h (Fin.ext q)
    rw [if_neg (by omega),if_neg h]
    unfold encode
    congr 3
    apply Fin.ext
    dsimp
    omega

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
