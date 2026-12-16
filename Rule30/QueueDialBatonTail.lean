import Rule30.QueueDialBatonShunt

/-! One synchronizing strip per western period proves a finite patch for any command prefix and the four-cell shift. -/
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
open Routing Routing.Op
open Control hiding Word

open Recurrent (ring)
open Rule30.Packet
private def marks := [3,13,18,22,30,43,46,49,56,73,78,86,91]
private def cells := ring >>> 11268
private theorem tests : Routing.Sync.test 211 cells 0 192 marks=true := by decide +kernel

private theorem seen (n : Nat) : Has profile (-1150-12238*(n:Int)) 211 cells := by
  intro i hi
  rw [cells,Nat.testBit_shiftRight,Five.Dwell.profile,if_pos (by omega),Recurrent.ground,if_pos (by omega)]
  congr 1;omega

def outer (x : Row) (n : Nat) :=
  ∀i : Int,i< -939-12238*(n:Int) → x i=profile i

private theorem past {n : Nat} (h : outer (Recurrent.turn x) n) : outer x (n+1) := by
  let j : Int := -1150-12238*(n:Int)
  intro i hi
  have f : Routing.Sync.Strip (Routing.Sync.slide profile marks.length)
      (Routing.Sync.slide profile marks.length)
      (Routing.Sync.slide x marks.length) i (j+192) := by
    rw [show marks.length=13 by decide]
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k hk
    have c := Five.Dwell.cycle (k+19) (by unfold j at hk;omega)
    have u := h (k+19) (by unfold j at hk;omega)
    change run profile 13 (k+19+13-19)=_ at c
    change run x 13 (k+19-6)=_ at u
    rw [show k+19+13-19=k+↑(13:Nat) by omega] at c
    rw [show k+19-6=k+↑(13:Nat) by omega] at u
    exact c.trans u.symm
  have e := Routing.Sync.check tests (seen n) (by omega : i≤-1150-12238*(n:Int)+↑(0:Nat)) f
  exact (e.same i (by omega)).symm

private theorem before {n : Nat} (h : outer y n) (e : LeftEq (Recurrent.turn x) y) :
    outer x (n+1) := past fun i l => (e _ (by omega)).trans (h i l)

private theorem spinBefore {n : Nat} (h : outer y n) : outer (spin.load y) (n+1) := by
  apply before h
  intro i l
  have a := (ready spinSafe y).2 i l
  change run _ 13 (i+13-19)=_ at a
  rw [show i+13-19=i-6 by omega] at a
  exact a

theorem entranceTail : outer (west4 entrance) 18 := by
  have a : outer (Five.load train profile) 15 := by
    intro i l
    exact Five.Dwell.tail train i (by rw [show train.length=5 by decide];omega)
  apply before (spinBefore (spinBefore a))
  intro i l
  have c := (ready shiftSafe (spin.load (spin.load (Five.load train profile)))).2 i l
  change run entrance 13 (i+13-23)=_ at c
  change run (west4 entrance) 13 (i-6)=_
  unfold west4
  rw [Recurrent.translate,show i-6-4=i+13-23 by omega]
  exact c

private theorem cmdBefore {n : Nat} (b : Bool) (h : outer (west4 y) n) :
    outer (west4 ((Dense.cmd (Five.code b)).load y)) (n+1) := by
  have safe : (Dense.cmd (Five.code b)).Safe := Dense.shielded (by decide +revert +kernel)
  apply before h
  intro i l
  have a := (ready safe y).2 (i-4) (by omega)
  change run _ 13 (i-4+13-19)=_ at a
  change run (fun j => (Dense.cmd (Five.code b)).load y (j-4)) 13 (i-6)=_
  rw [Recurrent.translate,show i-6-4=i-4+13-19 by omega]
  exact a

theorem prefixTail (u : Word) : outer (west4 (Five.load u entrance)) (18+3*u.length) := by
  induction u with
  | nil => exact entranceTail
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    exact cmdBefore b (cmdBefore false (cmdBefore false ih))

end Rule30.Penta.Dial.Baton
