import Rule30.QueueDialHarpSender

/-! One stage combines the active AND test, an independent late-bit sender and a return to the exchanged pair on the same 39-tick grid. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def back (y : Row) := Five.load post (Baton.spin.load (Baton.spin.load y))
def mount (y : Row) := Seesaw.deck
  (Baton.spin.load (Five.load pre (row (back y))))
def Ready (x y : Row) (a b : Bool) := Held x (mount y) (register a b)
def output (x : Row) := Recurrent.frame x 7
def resumeStage (x : Row) (d : Bool) := Recurrent.frame (sent (output x) d) 23

theorem begin (h : Ready x y a b) :
    Held (output x) (row (back y)) (before a b) := by
  have f : Live (Recurrent.frame (stepBy x 1) 1) pre (row (back y))
      (Seesaw.phase a (a ^^ b) false false+1) :=
    rotated (Seesaw.block h)
  have g := f.finish
  rw [prior] at g
  rw [output,show 7=3+1+3 from rfl,Recurrent.frame_add,Recurrent.frame_add]
  exact g

theorem endStep (h : Held x (back y) (after a b)) :
    Held (Recurrent.frame x 23) y (register b a) := by
  have f : Live x post (Baton.spin.load (Baton.spin.load y)) (after a b) := h
  have g := rotated (rotated f.finish)
  rw [later] at g
  rw [show 23=21+1+1 from rfl,Recurrent.frame_add,Recurrent.frame_add]
  exact g

theorem resumed (h : Ready x y a b) (d : Bool) :
    Held (resumeStage x d) y (register b (a ^^ d)) :=
  endStep (feedback (begin h) d)

theorem clean (x : Row) : sent x false=Recurrent.frame x 3 := by
  have p : resume x false=Recurrent.frame x 1 := by
    funext i
    change run (run x 8) 5 (i-6)=run x 13 (i-6)
    rw [←run_add]
  rw [sent,p,←Recurrent.frame_add]

theorem regular (x : Row) : resumeStage x false=stepBy x 11 := by
  rw [resumeStage,clean,output,←Recurrent.frame_add,←Recurrent.frame_add]
  rfl

theorem exchanged (h : Ready x y a b) : Held (stepBy x 11) y (register b a) := by
  have f := resumed h false
  rw [regular,Bool.xor_false] at f
  exact f

theorem stable : Seesaw.Stable mount := by
  intro x y n p
  have f := Routing.Op.preserve Baton.spinSafe
    (Routing.Op.preserve Baton.spinSafe p)
  have g := Routing.Op.preserve safe
    (Routing.Op.preserve Baton.spinSafe
      (Routing.Op.preserve Baton.spinSafe (Five.Dwell.preserve post f)))
  have z := Routing.Op.preserve Seesaw.firstSafe
    (Routing.Op.preserve Seesaw.secondSafe
      (Routing.Op.preserve Seesaw.thirdSafe
       (Routing.Op.preserve Baton.spinSafe (Five.Dwell.preserve pre g))))
  intro i l r
  refine z i ?_ r
  simp only [Baton.spin,driver,Seesaw.spread,Seesaw.gate,Seesaw.close,Dense.cmd,pre,post,List.length_cons,List.length_nil]
  omega

end Rule30.Penta.Dial.Harp
