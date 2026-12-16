import Rule30.PentaSpliceGate

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

def west (p : Bool) (y : Row) : Row := fun i => short p y (i-2)
def deck (p b : Bool) (y : Row) := (Dense.cmd (Five.code b)).load (west p y)
def readyIn (x : Row) (p b d : Bool) (y : Row) := Held x (deck p b y) (state d)
def born (b d : Bool) := evolve (Drive.beginBits b (state d)) 13

def n (b d : Bool) := (if d then (if b then 12 else 10) else (if b then 6 else 8) : Nat)
def plan (b d : Bool) := Stride.parse
  (if d then (if b then "33313" else "33331") else (if b then "131113111" else "3111331"))

theorem certified (b d : Bool) :
    elapsed (plan b d)=13 ∧ 3≤n b d ∧
    checkSteps (born b d) (n b d) 27 (Drive.beginBits b (state d)) (plan b d)=true ∧
    agree 3 (born b d) (if b || d then 6 else 2)=true := by
  decide +revert +kernel


theorem lead (h : readyIn x p b d y) :
    LeftEq (Recurrent.frame x 1) (west p y) ∧
    Has (Recurrent.frame x 1) 0 (n b d) (born b d) := by
  have k := Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)
  obtain ⟨v,t⟩ := readied k h.base
  have z : Has x (-19) 19 (Five.code b) := v
  obtain ⟨t1,_,t2,_⟩ := certified b d
  have f := Stride.sound (z.append (m:=8) (b:=packet (state d)) h.data) t2
  rw [t1] at f
  constructor
  · intro i l
    have g := t i l
    change run x 13 (i+13-19)=_ at g
    rw [show i+13-19=i-6 by omega] at g
    exact g
  intro i l
  rw [f i l,Recurrent.frame]
  congr 1 <;> omega


end Rule30.Penta.Splice
