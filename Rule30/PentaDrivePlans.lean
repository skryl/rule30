import Rule30.PentaRailBoundary
import Rule30.Locality

namespace Rule30.Penta.Drive
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Live Held packet act eval compose)
open Print (stepBy pulse)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : List Bool} {s r a : Digit} {b : Bool}

def other (b : Bool) (s : Digit) : Digit :=
  (if b then [3,3,3,2,3] else [2,3,3,2,1])[s.val]!

def beginBits (b : Bool) (s : Digit) := join 1 19 (Five.code b) (packet s)
def swapped (b : Bool) (s : Digit) := evolve (beginBits b s) 8 ^^^ (1 <<< 10)
def tail := [Five.code false,Five.code false]

def plans (b : Bool) (s : Digit) : Dense.Steps := [
  [(15,"3311"),(6,"311"),(6,"3331111"),(9,"33313")],
  [(16,"1133"),(8,"311"),(10,"33331"),(8,"113113111")],
  [(16,"3113"),(8,"311"),(9,"1133113"),(8,"113113111")],
  [(14,"131111"),(7,"311"),(6,"3331111"),(9,"33313")],
  [(17,"3131"),(9,"131"),(10,"33331"),(10,"1131313")],
  [(16,"3113"),(8,"311"),(9,"1133113"),(8,"113113111")],
  [(16,"1133"),(7,"311"),(9,"33313"),(8,"113113111")],
  [(16,"3131"),(8,"131"),(9,"1133113"),(8,"113113111")],
  [(14,"131111"),(6,"311"),(6,"3331111"),(9,"33313")],
  [(17,"3131"),(9,"113"),(10,"33331"),(8,"113113111")]][5*b.toNat+s.val]!

def valid (b : Bool) (s : Digit) : Dense.Steps → Bool
  | (m,p)::(n,q)::ps =>
    let u := Stride.parse p
    let v := Stride.parse q
    let z := beginBits b s
    let d := swapped b s
    (elapsed u == 8) && checkSteps (evolve z 8) m 27 z u &&
    (elapsed v == 5) && checkSteps (evolve d 5) n m d v &&
    Five.check (other b s) tail ps n (evolve d 5)
  | _ => false

theorem checked (b : Bool) (s : Digit) :
    valid b s (plans b s)=true := by decide +revert +kernel

theorem different (b : Bool) (s : Digit) :
    act b s ≠ other b s := by decide +revert +kernel


end Rule30.Penta.Drive
