import Rule30.DoubleTapePentArithmetic
import Rule30.TwoFiveFourthEdit

/-!
Every write of either bit in a zero continuation limb is live
when the fourth debit still borrows. The altered phase reaches
the same stationary handoff with the full next tape unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Alter
open Two.Feedback
open Five (Device)
open Five.Fourth.Edit (Index age pos hole flip exit resume returned out edited)
open Five.Guarded (after after_after)
open Recurrent (frame translate toggle)
set_option Elab.async false

def zero : Limb := ⟨false,false⟩
def program := zero.loop false
def digit := Five.Fourth.raw 2 false
def prior (side : Bool) := if side then 25 else 10
def atGate (x : Row) (side : Bool) := frame (port x 41) (prior side)
def suffix (side : Bool) :=
  if side then Device.map (leave false)
  else (Device.map (cross false)).seq (digit.seq (Device.map (leave false)))

def date (side : Bool) (i : Index) := 533+13*(prior side+2)+age i
def drift (side : Bool) : Int := 248+6*↑(prior side+2:Nat)
def site (side : Bool) (i : Index) := pos i-drift side
def changed (x : Row) (side : Bool) (i : Index) :=
  toggle (run x (date side i)) (site side i)

variable {x y : Row}

theorem one (x : Row) (side : Bool) (i : Index) (j : Int) :
    changed x side i j≠run x (date side i) j ↔ j=site side i := Recurrent.toggle_one _ _ _

theorem bounds (side : Bool) (i : Index) : date side i≤1053 := by decide +revert +kernel

theorem counts (side : Bool) : (suffix side).tape.length+prior side=35 := by
  change (suffix side).cost+prior side=_
  cases side <;> simp only [suffix,prior,digit,Device.cost_seq,Device.cost_map,
    Five.Fourth.cost,if_true,Bool.false_eq_true,if_false] <;> decide

theorem output (side : Bool) (i : Index) :
    (suffix side).action (returned i)=encode (out i) := by
  cases side <;> simp only [suffix,digit,Device.apply_seq,Device.apply_map,if_true,
    Bool.false_eq_true,if_false] <;> decide +revert +kernel

theorem selected (a : Down x (program.make y)) (m : Mode x 3) (side : Bool) :
    digit.Live (atGate x side)
      (Control.Dense.load (suffix side).tape (supply program.drift y)) 4 := by
  have h := Loop.released (p:=program) a m
  change (zero.device false).Live (port x 41) (supply program.drift y) (label 3) at h
  rw [Limb.device] at h
  have z := (Device.Live.split h).2
  rw [Device.cost_map,Device.apply_map] at z
  cases side with
  | false => exact (Device.Live.split z).1
  | true =>
    have f := (Device.Live.split (Device.Live.split z).2).2
    rw [Device.cost_map,Device.apply_map,Five.Fourth.cost,←Recurrent.frame_add,
      ←Recurrent.frame_add] at f
    exact (Device.Live.split f).1

theorem shifted (x : Row) (side : Bool) (i : Index) :
    flip (atGate x side) i=fun a => changed x side i (a-drift side) := by
  have v (a : Int) :
      hole (atGate x side) i a=run x (date side i) (a-drift side) := by
    rw [Five.Fourth.Edit.hole,atGate,←Recurrent.frame_add,port,Three.Cards.port,
      ←Recurrent.frame_add]
    unfold Recurrent.frame
    rw [translate,←run_add,show shift x (-2)=(fun b => x (b-2)) from rfl,translate]
    congr 1 <;> simp only [date,drift] <;> omega
  funext a
  simp only [Five.Fourth.Edit.flip,changed,toggle,site,v,
    show (a-drift side=pos i-drift side)=(a=pos i) by apply propext;omega]

theorem moved (x : Row) (side : Bool) (i : Index) :
    frame (resume (atGate x side) i) (suffix side).tape.length=
      Five.Guarded.after (changed x side i) (1053-date side i) (1541-date side i) := by
  have h := counts side
  have b := bounds side i
  have t : age i≤6 := by unfold age;omega
  funext j
  rw [Five.Fourth.Edit.resume,←Recurrent.frame_add,frame]
  unfold Five.Fourth.Edit.exit
  rw [shifted,translate,←run_add,translate,Five.Guarded.after,shift,Ruler.frame]
  congr 1 <;> simp only [date,drift] at * <;> omega

theorem reroute (a : Down x (program.make y)) (m : Mode x 3) (side : Bool) (i : Index) :
    let z := run (changed x side i) (8756-date side i)
    Down z y ∧ Mode z (out i) := by
  have b := (suffix side).run (edited (selected a m side) i)
  rw [output,moved] at b
  have r := Loop.absorb (p:=program) b
  have j : program.drift=644 := by
    change 404+6*(zero.device false).cost=_
    rw [Limb.cost]
  have z := bounds side i
  dsimp only at r
  rw [decode_encode,after_after,j,show 455+Quad.time 644=7703 by rfl,
    show 611+Quad.cells 644=7215 by rfl,
    show 1053-date side i+7703=8756-date side i by omega,
    show 1541-date side i+7215=8756-date side i by omega,←Three.Cards.run_after] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Alter
