import Rule30.QueueDialBatonEmission

/-! One literal diagnostic edit at the emitting tap. It changes the phase at the end of the sweep and suppresses every formerly high late input afterwards. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}

def afterFlip (x : Row) (u k : Nat) :=
  run (Recurrent.toggle (run x (39*u+8)) (-1-18*↑u)) (39*(k-u)) (-1-18*↑k)

theorem switch (x : Row) (u : Nat) :
    Drive.switch (stepBy x u) =
      fun i => Recurrent.toggle (run x (39*u+8)) (-1-18*↑u) (i-18*↑u) := by
  funext i
  unfold Drive.switch Recurrent.toggle stepBy Recurrent.frame
  rw [Recurrent.translate,←run_add,show 13*(3*u)=39*u by omega,
    show 6*↑(3*u:Nat)=18*(u:Int) by omega]
  simp only [show (i-18*↑u= -1-18*↑u)=(i= -1) by apply propext;omega]

theorem edited (x : Row) (u k : Nat) (l : u<k) :
    afterFlip x u k=pulse (Drive.alternate (stepBy x u)) (k-u-1) := by
  rw [Drive.entry,switch,Recurrent.translate,afterFlip,show k-u-1+1=k-u by omega]
  congr 1;omega

theorem shadow (h : Live x w profile s) (i : Nat) (l : i<w.length) :
    ∃r,r≠Five.eval w s ∧
      Ready (stepBy (Drive.alternate (stepBy x i)) (w.length-i-1)) r := by
  let u := w.take i
  let v := w.drop (i+1)
  have g : w=u++w[i]::v := by
    unfold u v;rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  have n : u.length=i := by unfold u;rw [List.length_take_of_le (by omega)]
  have m : v.length=w.length-i-1 := by unfold v;rw [List.length_drop];omega
  have p : Live x (u++w[i]::v) profile s := by rwa [←g]
  have f := p.execute
  rw [n] at f
  have q := (Drive.feedback f).finish
  rw [m] at q
  refine ⟨_,?_,q⟩
  have k : Five.eval w s=Five.eval v (Five.act w[i] (Five.eval u s)) := by
    calc
      _ = Five.eval (u++w[i]::v) s := congrArg (fun a => Five.eval a s) g
      _ = _ := by rw [Five.compose,Five.eval]
  rw [k]
  exact Ne.symm (Drive.persists _ _ _ (Drive.different _ _))

theorem absent (h : Live x w profile s) (i j : Nat) (l : i<w.length)
    (f : w.length≤j) (on : (late x j).1=true) : afterFlip x i j=false := by
  obtain ⟨r,d,z⟩ := shadow h i l
  have a : Ready (stepBy x w.length) (Five.eval w s) := h.finish
  have p := lamp a (j-w.length)
  rw [←Rail.add,Nat.add_sub_of_le f,physical] at p
  rw [p,Rail.dual,decide_eq_true_eq] at on
  have off : phase r (j-w.length)≠4 := by
    intro e
    have m := e.trans on.symm
    unfold phase at m
    exact d ((by decide : ∀b c g:Digit,b+g=c+g → b=c) _ _ _ m)
  have u : pulse (stepBy (Drive.alternate (stepBy x i)) (w.length-i-1)) (j-w.length)=false := by
    have b := lamp z (j-w.length)
    rw [decide_eq_false off] at b
    exact congrArg Prod.fst b
  rw [←Print.shifted,show w.length-i-1+(j-w.length)=j-i-1 by omega] at u
  exact (edited _ _ _ (by omega)).trans u

end Rule30.Penta.Dial.Baton
