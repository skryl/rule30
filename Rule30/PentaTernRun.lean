import Rule30.PentaTernAlarm

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

def preset (w : Bits) (east : Row) : Row := fun i =>
  if i<0 then Five.load w Five.Dwell.profile i
  else if i<8 then (Five.packet 0).testBit i.toNat else east i

theorem presetWest (w : Bits) (east : Row) (i : Int) (l : i< -939-633*↑w.length) :
    preset w east i=Recurrent.ground (i-92) := by
  have g := Five.Dwell.tail w
  rw [preset,if_pos (by omega),g i (by omega),Five.Dwell.profile,if_pos (by omega)]

theorem presetEast (w : Bits) (east : Row) (i : Int) (l : 7<i) :
    preset w east i=east i := by
  rw [preset,if_neg (by omega),if_neg (by omega)]

theorem loaded (w : Bits) (east : Row) :
    Five.Live (preset w east) w Five.Dwell.profile 0 := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i l
  rw [preset,if_neg (by omega),if_pos (by omega),show (0+(i:Int)).toNat=i by omega]


theorem sameFrame (x : Row) (k : Nat) : frame x k=Recurrent.frame x (3*k) := by
  funext i
  unfold frame Recurrent.frame
  rw [show 13*(3*k)=39*k by omega,show 6*↑(3*k:Nat)=18*(k:Int) by omega]

theorem sameMark (x : Row) (k : Nat) : lamp x k=run (frame x k) 8 (-1) := by
  unfold frame
  rw [Recurrent.translate,←run_add]
  rfl

theorem stepFrame (x : Row) (k : Nat) :
    frame x (k+1)=Recurrent.frame (frame x k) 3 := by
  rw [sameFrame,Nat.mul_succ,Recurrent.frame_add,sameFrame]

theorem distinct {t : Digit} {k : Nat} (a : holds x k s) (b : holds x k t) : s=t := by
  have sep : ∀s t : Digit, (∀i : Fin 8,
      (Five.packet s).testBit i.val=(Five.packet t).testBit i.val) → s=t := by
    decide +kernel
  exact sep _ _ (fun i => (a _ i.isLt).trans (b _ i.isLt).symm)


end Rule30.Penta.Tern
