import Rule30.PentaPitchDelivery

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
variable {X : Wire.Film}

def duration (c : Code Q) := 39*width c.size
def drift (c : Code Q) (j : Nat) : Int := 18*↑(width c.size*j)
def startRow (f : Points) (j : Nat) := Cord.set (f j).1 (f j).2

/-- The lab coordinates of the assisted run. Each slot is an
ordinary Rule 30 evolution after the input contact. -/
def film (c : Code Q) (f : Points) : Wire.Film := fun t i =>
  let j := t/duration c
  run (startRow f j) (t%duration c) (i+drift c j)

theorem spanPos (c : Code Q) : 0<duration c := by
  have := widthLarge c
  unfold duration
  omega

theorem within (c : Code Q) (f : Points) (j t : Nat) (l : t<duration c) (i : Int) :
    film c f (duration c*j+t) i=run (startRow f j) t (i+drift c j) := by
  simp only [film,Nat.mul_add_div (spanPos c),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]


theorem onFilm (c : Code Q) (f : Points) : sampled c f (film c f) := by
  intro j h l
  have a : Wire.send (issued c.size j h)=duration c*j+(39*h+8) := by
    rw [Wire.send,duration,issued,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [a,within c f j _ (by unfold duration;omega),tap,Tern.lamp]
  have b : Wire.pin (issued c.size j h)+drift c j= -1-18*(h:Int) := by
    unfold Wire.pin issued drift
    omega
  rw [b]
  rfl

theorem taken (g : Wired p c d s₀ w f) (l : 10≤c.size) (j : Nat) :
    delivered p c d s₀ (film c f) (width c.size*j)=(f j).2 :=
  delivers g l (onFilm c f) j


end Rule30.Penta.Pitch
