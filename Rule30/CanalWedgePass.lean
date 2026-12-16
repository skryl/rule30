import Rule30.CanalWedgeWrite

namespace Rule30.Coupler.Wedge.Drain
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Copper.Pad (program)
open Copper.Loop (pairs token sizePairs Setup)
open Pulse (Word)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (live state plus successor)
set_option maxRecDepth 6000
set_option Elab.async false

/-! Two further complete passes reduce the source question to a fixed table. -/
variable (n : Nat) (l : Label)

def middle (v : Label) := (scan true (fields v)).2
def later (m : Nat) (v : Label) := middle v ++ List.replicate (rounds m) false

def base (v : Label) :=
  let q := scan true (middle v)
  cfg (!q.1) q.2

def turn (m : Nat) (v : Label) := count m + (written m v).length
def endTurn (m : Nat) (v : Label) := turn m v + (later m v).length

theorem middled : scan true (fields l)=(true,middle l) := by
  obtain ⟨a,b,c,d⟩ := l
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem shed (j : Nat) : scan true (pairs j)=(true,List.replicate j false) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pairs,scan,scan]
    change ((scan true (pairs j)).1,[false]++([]++(scan true (pairs j)).2))=_
    rw [ih,List.replicate_succ];rfl

theorem zeros (p : Bool) :
    scan p (List.replicate (rounds n) false)=(!p,[]) := by
  induction n with
  | zero => cases p <;> rfl
  | succ n ih =>
    rw [show rounds (n+1)=rounds n+1+1 by unfold rounds; omega,
        List.replicate_succ,List.replicate_succ,scan,scan]
    simp [emit,ih]

theorem changed : current n l (turn n l)=cfg true (later n l) := by
  rw [turn,current,state,plus]
  change iterateSource CTS.next (current n l (count n)) _=_
  rw [generated,complete,written,join,middled]
  simp only [shed,later]

theorem reduced : current n l (endTurn n l)=base l := by
  rw [endTurn,current,state,plus]
  change iterateSource CTS.next (current n l (turn n l)) _=_
  rw [changed,complete,later,join]
  simp [base,zeros]

end Rule30.Coupler.Wedge.Drain
