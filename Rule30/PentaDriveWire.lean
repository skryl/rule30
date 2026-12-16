import Rule30.PentaDrivePlans

namespace Rule30.Penta.Drive
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Live Held packet act eval compose)
open Print (stepBy pulse)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : List Bool} {s r a : Digit} {b : Bool}

def switch (x : Row) := Recurrent.toggle (run x 8) (-1)
def resume (x : Row) : Row := fun i => run (switch x) 5 (i-6)
def alternate (x : Row) := Recurrent.frame (resume x) 2

theorem contact (h : Live x (b::v) y s) :
    Has x (-19) 27 (beginBits b s) ∧
    LeftEq (resume x) (Dense.load tail (Five.load v y)) := by
  have g : LeftEq x ((Dense.cmd (Five.code b)).load
      (Dense.load tail (Five.load v y))) := h.base
  obtain ⟨a,k⟩ := readied (Dense.shielded
    (q:=Five.code b) ((show ∀c : Bool, Dense.safe (Five.code c)=true by decide +kernel) b)) g
  have z : Has x (-19) 19 (Five.code b) := a
  refine ⟨z.append (m:=8) (b:=packet s) h.data,?_⟩
  intro i l
  have p := k i l
  change run x 13 (i+13-19)=_ at p
  rw [show 13=8+5 from rfl,run_add,show i+13-19=i-6 by omega] at p
  rw [resume,←p]
  apply light_cone
  intro j _ e
  rw [switch,Recurrent.toggle,if_neg (by omega)]


end Rule30.Penta.Drive
