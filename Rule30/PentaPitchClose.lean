import Rule30.PentaPitchProbe

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Control (Dense.load)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}

def finish (t : Bool) (s : Digit) : Digit :=
  if s=2 then phase t else if s=3 then phase (!t) else s

theorem xorResult (t q b : Bool) : finish t (saved q b)=phase (xor q (b && t)) := by
  cases q <;> cases b <;> cases t <;> rfl

def close (t : Bool) := (Device.map (finish t)).seq ((Device.map id).seq (Device.map id))

theorem cost (t : Bool) : (close t).cost=30 := by
  rw [close,Device.cost_seq,Device.cost_seq,Device.cost_map,Device.cost_map]

theorem change (t : Bool) (s : Digit) : (close t).action s=finish t s := by
  simp only [close,Device.apply_seq,Device.apply_map,id_eq]

def rest (R : Nat) := zeros (5*(R-2))

def back (R : Nat) (t : Bool) (y : Row) := Control.Dense.load (close t).tape (Five.load (rest R) y)

def width (R : Nat) := 20*R
def western (R : Nat) (t b : Bool) (y : Row) := Five.load (front R b) (back R t y)

theorem finishAt (l : 2≤R) (h : Live x (front R b) (back R t y) (phase q)) :
    Held (Tern.frame x (width R)) y (phase (xor q (b && t))) := by
  have a := h.finish
  rw [frontLength l,store l] at a
  have d : (close t).Live (Recurrent.frame x (3*(15*R))) (Five.load (rest R) y) (saved q b) := a
  have e := (close t).run d
  rw [change,xorResult] at e

  have z := Five.Live.finish (u:=rest R) (y:=y) e
  have a' : (close t).tape.length=30 := cost t
  rw [rest,zerosLength,zeroCycle,←Recurrent.frame_add,←Recurrent.frame_add,a'] at z
  rw [Tern.sameFrame,width,show 3*(20*R)=3*(15*R)+(30+3*(5*(R-2))) by omega]
  exact z


end Rule30.Penta.Pitch
