import Rule30.PentaCordBoard

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

variable {q : Input}

def beam (b : Bool) (s : Digit) := !b && decide (s=4)

def actOn : Input → Digit → Digit
  | .early b,s => Five.act b s
  | .late c,s => if c=beam false s then Five.act false s else Drive.other false s

theorem level (h : Ready x s) (b : Bool) :
    tap x b=Rail.dual (beam b s) := by
  have a := supply h b
  rw [tap,Rail.dual,Rail.dark a,Print.flash a]
  rfl

theorem modified (x : Row) :
    (fun j => run (Drive.switch x) 31 (j-18))=Drive.alternate x := by
  funext j
  rw [Drive.alternate,Recurrent.frame]
  unfold Drive.resume
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem normal (h : Ready x s) (b : Bool) :
    Ready (step x (.early b)) (Five.act b s) := by
  rw [ordinary]
  exact (supply h b).next

theorem driven (h : Ready x s) (q : Input) :
    Ready (step x q) (actOn q s) := by
  cases q with
  | early b => exact normal h b
  | late c =>
    have r := zero h
    have a : run x 8 (-1)=beam false s := Print.flash r
    rw [actOn]
    split
    · rename_i e
      have eq : second x (.late c)=run x 8 := by
        funext i
        rw [second,set]
        split
        · rename_i l
          rw [l,a,e]
        rfl
      unfold step
      rw [eq,show (fun j => run (run x 8) 31 (j-18))=Recurrent.frame x 3 by
        funext j;rw [←run_add];rfl]
      exact r.next
    rename_i e
    have eq : second x (.late c)=Drive.switch x := by
      funext i
      rw [second,set,Drive.switch,Recurrent.toggle]
      split
      · rename_i l
        rw [l,a]
        exact (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _ e
      rfl
    unfold step
    rw [eq,modified]
    exact Drive.feedback r

end Rule30.Penta.Cord
