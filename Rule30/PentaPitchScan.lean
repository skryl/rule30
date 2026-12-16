import Rule30.PentaPitchFilter
import Rule30.PentaPitchWireLoad

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

def scanner (p : Program Q) (c : Code Q) (d : Token Q) : Wire.Bits := fun k =>
  listen p c d (k/width c.size) (k%width c.size)

def sampled (c : Code Q) (f : Points) (x : Wire.Film) :=
  ∀j h,h<width c.size →
    x (Wire.send (issued c.size j h)) (Wire.pin (issued c.size j h))=
      tap (f j).1 (f j).2 h

theorem quotient (c : Code Q) (j h : Nat) (l : h<width c.size) :
    issued c.size j h/width c.size=j ∧ issued c.size j h%width c.size=h := by
  rw [issued,Nat.mul_add_div (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem division (c : Code Q) (k : Nat) :
    ∃j h,k=issued c.size j h ∧ h<width c.size := by
  exact ⟨_,_,(Nat.div_add_mod k (width c.size)).symm,
    Nat.mod_lt k (by have := widthLarge c;omega)⟩


theorem scannerPeriod (p : Program Q) (c : Code Q) (d : Token Q) (k : Nat) :
    scanner p c d (k+width c.size*c.size)=scanner p c d k := by
  obtain ⟨j,h,rfl,l⟩ := division c k
  rw [show issued c.size j h+width c.size*c.size=issued c.size (j+c.size) h by
      rw [issued,issued,Nat.mul_add];omega]
  have a := quotient c j h l
  have b := quotient c (j+c.size) h l
  simp only [scanner,a.1,a.2,b.1,b.2,listen,echo,maskCycle,phaseLetter]

theorem scan {X : Wire.Film} (e : sampled c f X) (p : Program Q) (d : Token Q)
    (j h : Nat) (l : h<width c.size) :
    Wire.voltage (scanner p c d) X (issued c.size j h)=found p c d f j h := by
  have a := quotient c j h l
  rw [Wire.voltage,scanner,a.1,a.2,e j h l,found]


end Rule30.Penta.Pitch
