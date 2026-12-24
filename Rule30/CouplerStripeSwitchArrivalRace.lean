import Rule30.CouplerStripeSwitchArrivalRound
import Rule30.CouplerStripeSwitchArrivalAtlas

/-! Four independent offers. Each sender picks one packet using
only its own bit and one slot using only its own natural number. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (code prior evaluate)

abbrev Offer := Nat × Bool

structure Race where
  hold : Offer
  set : Offer
  invert : Offer
  clear : Offer

def packet (p : Bool × Bool) (q : Bool) :=
  (representative p,prior (representative p) ^^ q)

theorem stored (p : Bool × Bool) (q : Bool) :
    code (packet p q).1=p ∧ operand (packet p q).1 (packet p q).2=q := by
  cases p
  decide +revert +kernel

namespace Race

variable (r : Race)

def winner :=
  min (min (4*r.hold.1) (4*r.set.1+1)) (min (4*r.invert.1+2) (4*r.clear.1+3))

def kind (i : Nat) := (decide (2≤i%4),decide (i%2=1))

def selected (i : Nat) :=
  if i%4=0 then r.hold else if i%4=1 then r.set else if i%4=2 then r.invert else r.clear

def atSlot (i : Nat) :=
  if i=(4*r.hold.1) ∨ i=4*r.set.1+1 ∨ i=4*r.invert.1+2 ∨ i=4*r.clear.1+3
  then some (packet (kind i) (r.selected i).2) else none

theorem independent :
    r.atSlot (4*r.hold.1)=some (packet (false,false) r.hold.2) ∧
    r.atSlot (4*r.set.1+1)=some (packet (false,true) r.set.2) ∧
    r.atSlot (4*r.invert.1+2)=some (packet (true,false) r.invert.2) ∧
    r.atSlot (4*r.clear.1+3)=some (packet (true,true) r.clear.2) := by
  unfold atSlot selected kind
  simp only [
    show (4*r.hold.1)%4=0 by omega,show (4*r.hold.1)%2=0 by omega,
    show (4*r.set.1+1)%4=1 by omega,show (4*r.set.1+1)%2=1 by omega,
    show (4*r.invert.1+2)%4=2 by omega,show (4*r.invert.1+2)%2=0 by omega,
    show (4*r.clear.1+3)%4=3 by omega,show (4*r.clear.1+3)%2=1 by omega]
  simp

def choice := kind r.winner
def data := (r.selected r.winner).2
def chosen := packet r.choice r.data

theorem lead : Leading r.atSlot r.winner r.chosen.1 r.chosen.2 := by
  constructor
  · intro i l
    unfold winner at l
    rw [atSlot,if_neg (by omega)]
  rw [atSlot,if_pos (by unfold winner;omega)]
  rfl

theorem finite (i : Nat)
    (e : 4*(r.hold.1+r.set.1+r.invert.1+r.clear.1+1)≤i) : r.atSlot i=none := by
  rw [atSlot,if_neg (by omega)]

theorem priority :
    r.choice=(if r.hold.1≤r.set.1 ∧ r.hold.1≤r.invert.1 ∧ r.hold.1≤r.clear.1 then (false,false)
      else if r.set.1≤r.invert.1 ∧ r.set.1≤r.clear.1 then (false,true)
      else if r.invert.1≤r.clear.1 then (true,false) else (true,true)) := by
  unfold choice kind winner
  split
  · rw [decide_eq_false (by omega),decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)]
  split
  · rw [decide_eq_true (by omega),decide_eq_false (by omega)]
  rw [decide_eq_true (by omega),decide_eq_true (by omega)]

end Race

end Rule30.WriteChain.Switch.Arrival
