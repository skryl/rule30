import Rule30.PentaPitchCapture

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Control (Dense.load)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}

def front (R : Nat) (b : Bool) := b::zeros (15*R-1)

theorem zerosLength (k : Nat) : (zeros k).length=k := List.length_replicate

theorem frontLength (l : 2≤R) (b : Bool) : (front R b).length=15*R := by
  rw [front,List.length_cons,zerosLength]
  omega

theorem store (l : 2≤R) (q b : Bool) : eval (front R b) (phase q)=saved q b := by
  rw [front,show 15*R-1=4+5*(3*R-1) by omega,remember]

theorem tag (h : Live x (front R b) y (phase q))
    (r : Bool) (i : Nat) (a : i<15*R) (e : i%5=column r) :
    Tern.lamp x i=(b && decide (q=r)) := by
  let v := b::zeros (column r - 1+5*(i/5))
  have c : 0<column r ∧ column r<5 := by cases r <;> decide
  have z : v.length=i := by simp only [v,List.length_cons,zerosLength];omega
  let u := zeros (15*R-i-1)
  have p : front R b=v++false::u := by
    rw [front,show 15*R-1=(column r-1+5*(i/5))+(15*R-i-1+1) by omega,addZeros]
    rfl
  rw [p] at h
  have d := Five.Live.execute h
  rw [z,←Tern.sameFrame] at d
  rw [Tern.sameMark,Print.flash d]
  exact select q b r (i/5)


end Rule30.Penta.Pitch
