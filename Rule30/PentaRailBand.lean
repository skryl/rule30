import Rule30.PentaRailPair

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open Print (row5 gateNext)

theorem paired (h : Live x (row5 b ++ v) y s) :
    band x 0=(Print.window x 0).map dual := by
  simp only [row5,List.append_assoc] at h
  have h1 := gateNext h
  have h2 := gateNext h1
  have h3 := gateNext h2
  have h4 := gateNext h3
  have p := wire h1
  have q := wire h2
  have r := wire h3
  have t := wire h4
  simp only [←add,←Print.shifted,Nat.add_zero] at p q r t
  rw [band,Print.window,wire h,p,q,r,t]
  rfl

theorem emitted (h : Live x (glyph b a ++ v) y s) :
    band x 8=(mask b (s+a)).map dual := by
  rw [←Print.printed h]
  rw [glyph,List.append_assoc,List.append_assoc] at h
  exact (band_add x 8 0).trans ((paired (Print.moveNext h)).trans
    (congrArg (List.map dual) (Print.window_shift x 8 0).symm))


end Rule30.Penta.Rail
