import Rule30.TagRelayApexChecks
import Rule30.HiddenTileAshLane

/-! The phase-5 launch adds one isolated high at a stationary sensor. The adjacent stock cell masks the discrepancy for every site farther west. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

open Rotor.Front.Pair.Compass (Lane)

private theorem clearance (i : Nibble) : -239-↑(tick i)≤gap i-3+1 := by decide +revert +kernel

variable {x : Row} {i : Nibble} {t n : Nat} {j : Int}

theorem Trigger.hears (h : Trigger x i) (t : Nat) : run x t (-239)=Apex.beat i t := by
  by_cases l : t<tick i
  · exact early h l
  have u := clearance i
  have w : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have g := Ash.corridor w (r:=t-tick i) (i:= -239-↑t) (by omega)
  rw [←Ruler.add,show tick i+(t-tick i)=t by omega,
    show 90+tick i+(t-tick i)=90+t by omega,frame,Int.sub_add_cancel] at g
  rw [Apex.beat,if_neg (by rintro ⟨rfl,rfl⟩; change ¬1453<1500 at l;omega)]
  exact g

theorem stockAt (t : Nat) (j : Int) :
    run (stock 90) t j=stock (90+t) (j-↑t) := by
  rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,Int.sub_add_cancel]

theorem Trigger.far (h : Trigger x i) (t : Nat) (j : Int) (l : j< -239) :
    run x t j=run (stock 90) t j := by
  induction t generalizing j with
  | zero => rw [run,run,h.1 _ (by omega),west,if_pos (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega)]
    by_cases e : j+1< -239
    · rw [ih _ e]
    rw [show j+1= -239 by omega,h.hears,Apex.beat]
    split
    · rename_i a
      have u : run (stock 90) t j=true := by
        rw [show t=1453 by omega,show j= -240 by omega,stockAt]
        decide
      rw [u]
      simp [localRule]
    rw [stockAt t (-239)]

theorem Corridor.hears (g : Corridor x n i) (a : plan.rail n-2≤j-↑t) (l : j≤ -239) :
    run x t j=(if j= -239 ∧ i=5 ∧ t=1453 then true else stock (90+t) (j-↑t)) := by
  let y : Row := fun j => if j<0 then west j else x j
  have h : Trigger y i := by
    refine ⟨fun j q => if_pos q,?_⟩
    intro k q
    rw [←samePulse,←g.2.2 _ q]
    simp [y,show ¬(k:Int)<0 by omega]
  have e : ∀r,plan.rail n-2≤r → x r=y r := by
    intro r p
    unfold y
    split
    · exact g.2.1 _ p ‹_›
    rfl
  have s := Ruler.same e t (j-↑t) a
  rw [frame,frame,Int.sub_add_cancel] at s
  rw [s]
  by_cases u : j= -239
  · subst j;rw [h.hears,Apex.beat];simp
  rw [if_neg (by omega),h.far _ _ (by omega),stockAt]


end Rule30.TagRelay.Apex
