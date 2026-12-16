import Rule30.TagRelayApexShuttleTwice

/-! Absolute coordinates and detector on the fixed-exterior
installation. The bit emitted after the 2,3 write distinguishes
two ordinary futures of rows differing at exactly one site. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
open Rotor.Front.Pair.Compass.DoubleTape
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 500

def offset (u : Word) := Remote.site (Remote.index (total u))
def secondSite (u : Word) := 42512-offset u
def after (u : Word) (r : Bool) := Rotor.Front.shift (secondRow (arrival u) r) (offset u)

theorem aligned (u : Word) :
    run (raw.row (ForwardLoom.Bobbin.Fifo.load u)) (541959*u.length)=
      Rotor.Front.shift (arrival u) (offset u) := by
  rw [installed,encoded,Remote.translated]
  rfl

theorem ready {l m r : Nat} (h : Fits l m r) (b : Bool)
    (a : Load.first (mark r m)=(if b then 1 else 4)) (s : second r=1) :
    Ten (arrival (records l m r)) (initial b) := by
  have g := open_ten (records l m r)
  rw [reverse,show (records l m r).length=(records r m l).length by rw [length,length];omega] at g
  have l' := loaded h
  have z := (unique _ _ _ l'.1 (admitted b)).mp
    (l'.2.trans (by rw [output,show Load.first (r+1+m)=_ from a,s];cases b <;> rfl))
  rwa [z] at g

variable {u : Word} {b : Bool}

theorem unedited (h : Ten (arrival u) (initial false)) :
    after u false=
      run (raw.row (ForwardLoom.Bobbin.Fifo.load u)) (541959*u.length+1523949) := by
  have z : low (arrival u)=run (arrival u) 440031 := by
    funext j
    exact Classical.byContradiction fun n => Bool.noConfusion ((h.first_edit j).mp n).1
  rw [after,secondRow,if_neg (by decide),contact,z,←run_add,
    run_add _ (541959*u.length) 1523949,aligned,Remote.translated]

theorem difference (h : Ten (arrival u) (initial b)) (j : Int) :
    after u true j≠after u false j ↔ j=secondSite u := by
  simp only [after,Rotor.Front.shift,secondRow,if_true,Bool.false_eq_true,if_false,h.one,secondSite]
  omega

theorem timing (h : Ten (arrival u) (initial b)) (r : Bool) (t : Nat) :
    Remote.First (after u r) t ↔ t+(541959*u.length+1523949)=due u ∧ r=false := by
  rw [after,offset,(h.completion r).first (by unfold Remote.index total steps;omega)]
  apply and_congr_left
  intro _
  unfold due Remote.date total steps
  omega

theorem suppressed (h : Ten (arrival u) (initial b)) :
    ¬Remote.alarm.eventually (after u true) := by
  rw [after,offset,(h.completion true).eventually (by unfold Remote.index total steps;omega)]
  decide

end Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
