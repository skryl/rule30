import Rule30.CompassBellApertureSevenSoundPowerEdit

/-! A one-cell diagnostic one ordinary tick before contact.
A local choice of one neighbor inverts the signal without
changing any of the western preparation at contact. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry renaming flip → flipCell
open SparseTag (Bits)

def neighbor (x : Row) (p : Int) := if x p then p-1 else p+1
def nudge (x : Row) (p : Int) := flipCell x (neighbor x p)

theorem west (x : Row) (p : Int) (h : Rule30.step x (p-1)=false) :
    ∀i<p,Rule30.step (nudge x p) i=Rule30.step x i := by
  intro i l
  cases e : x p with
  | false =>
    unfold Rule30.step nudge neighbor flipCell Tower.trial
    simp only [e,Bool.false_eq_true,if_false]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  | true =>
    have a : x (p-2)=true := by
      have q : localRule (x (p-2)) (x (p-1)) true=false := by
        rwa [Rule30.step,show p-1-1=p-2 by omega,show p-1+1=p by omega,e] at h
      cases z : x (p-2) <;> simp [localRule,z] at *
    unfold Rule30.step nudge neighbor flipCell Tower.trial
    rw [e,if_pos rfl,if_neg (by omega)]
    obtain r|r|r : i=p-1 ∨ i=p-2 ∨ i<p-2 := by omega
    · rw [r,if_pos rfl,show p-1+1=p by omega,if_neg (by omega),e]
      simp [localRule]
    · rw [r,if_neg (by omega),show p-2+1=p-1 by omega,if_pos rfl,a]
      simp [localRule]
    rw [if_neg (by omega),if_neg (by omega)]

theorem invert (x : Row) (p : Int) :
    Rule30.step (nudge x p) p=(!Rule30.step x p) := by
  cases e : x p <;>
    simp [Rule30.step,localRule,nudge,neighbor,flipCell,Tower.trial,e,
      show p≠p+1 by omega,show p≠p-1 by omega,show p-1≠p+1 by omega,show p+1≠p-1 by omega] <;>
    cases x (p-1) <;> cases x (p+1) <;> decide

def previous (w : Bits) := run (code.row w) (time w-1)
def changeAt (w : Bits) := neighbor (previous w) (pin w)
def beforeEdit (w : Bits) := nudge (previous w) (pin w)
def afterEdit (w : Bits) := Rule30.step (beforeEdit w)

variable (w : Bits)

theorem nearFlip :
    (changeAt w=pin w-1 ∨ changeAt w=pin w+1) ∧
    ∀i,beforeEdit w i≠previous w i ↔ i=changeAt w := by
  constructor
  · unfold changeAt neighbor;split <;> simp
  intro i
  change flipCell (previous w) (changeAt w) i≠previous w i ↔ _
  by_cases h : i=changeAt w <;> simp [flipCell,Tower.trial,h]

theorem contacted : Rule30.step (previous w)=run (physical w) (time w) := by
  rw [previous,encoded,←run]
  have g := later w
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]

theorem plate : Rule30.step (previous w) (pin w-1)=false := by
  have g := (entered w).1.2 31 (by decide)
  rw [show Shell.base (time w) (offset w)+1+↑(31:Nat)=pin w-1 by unfold pin;omega] at g
  rw [contacted,←g];rfl

theorem reversed (j : Nat) :
    Shell.Input (view (afterEdit w) j) (Shell.base (time w) (offset w+j)) (!(signal w)) := by
  have e : ∀i<pin w,afterEdit w i=run (physical w) (time w) i := by
    rw [←contacted];exact west _ _ (plate w)
  have g := Transfer.Data.free (entered w) e j
  have a : run (physical w) (time w) (pin w)=signal w := (entered w).2
  have b := invert (previous w) (pin w)
  rw [contacted,a] at b
  change Shell.Input _ _ (afterEdit w (pin w)) at g
  exact b ▸ g

private theorem anyGone {c : Fast.Clock} {i : Nat} {z : Row}
    (h : ForwardLoom.Spark.Local ForwardLoom.Spark.empty c i)
    (e : z (ForwardLoom.Spark.tap c i)=false) : c.parse z (3*i) []=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  exact Bool.false_ne_true (e.symm.trans (h z [] g))

theorem gone (h : Power (number w)) :
    (clock w).parse (fun i => afterEdit w (i+↑(time w))) (3*trial w) []=false := by
  apply anyGone (localAt w (Nat.le_refl _))
  have y : afterEdit w (pin w)=false := by
    have b := invert (previous w) (pin w)
    have a : run (physical w) (time w) (pin w)=signal w := (entered w).2
    rw [contacted,a,(calibrated w).mpr h] at b
    exact b
  have e : ForwardLoom.Spark.tap (clock w) (trial w)+↑(time w)=pin w := position w
  rw [e,y]

theorem earlyVeto (h : Power (number w)) (j : Nat) :
    let y := view (afterEdit w) j
    Landing.InPhase y (time w) ∧ Two.QuietBoth y (time w) ∧ ¬alarmBit.eventually y := by
  have g := reversed w j
  rw [(calibrated w).mpr h] at g
  exact ⟨Shell.kept g,(Two.switched g).2.2.2 rfl,
    fun u => Bool.false_ne_true ((Shell.control g).1.mp u)⟩

theorem earlyTrigger (h : ¬Power (number w)) (j : Nat) :
    let y := view (afterEdit w) j
    Two.alarm.eventually y ∧ alarmBit.eventually y := by
  have g := reversed w j
  rw [Bool.eq_false_iff.mpr (fun u => h ((calibrated w).mp u))] at g
  exact ⟨(Two.switched g).1.mpr rfl,(Shell.control g).1.mpr rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
