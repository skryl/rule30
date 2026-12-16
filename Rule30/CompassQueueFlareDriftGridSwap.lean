import Rule30.CompassQueueFlareDriftGridDate
import Rule30.CompassQueueFlareDriftScanRun

/-! The complementary short mark, 10 in place of 01. It writes a singleton zero. When that zero returns to the front it changes the phase of every ordinary pair behind it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)

def span (m i : Nat) := 5*m+3+2*i
def data (m i : Nat) := pairs i ++ ([true,false] ++ pairs (m-i))

def shrink (m k : Nat) :=
  aphase (k+1) (spin k (zeros (m-(k+1)/2)))

def short (m q : Nat) : Cfg :=
  if q≤m then aphase (m+1+q) (zeros q) else
  if q≤3*m then shrink m (q-m) else
  if q≤5*m+1 then turn m [false] (q-(3*m+1)) else
  if q=5*m+2 then Scan.high (false::(pairs m ++ [false])) else
  turn m [true,false] (q-(5*m+3))

theorem shrink_step (m k : Nat) (h : k<2*m) :
    Next (shrink m (k+1)) (shrink m k) := by
  unfold shrink aphase spin
  by_cases e : k%2=0
  · rw [if_pos (by omega : (k+1+1)%2=0),if_neg (by omega : (k+1)%2≠0),if_neg (by omega : (k+1)%2≠0),
      if_pos e,show (k+1)/2=k/2 by omega,List.cons_append]
    refine ⟨(by intro g; cases g),?_⟩
    change Scan.high ((pairs (k/2) ++ zeros (m-(k+1+1)/2)) ++ [false])=_
    rw [List.append_assoc,zeros_end,show m-(k+1+1)/2+1=m-k/2 by omega]
  rw [if_neg (by omega : (k+1+1)%2≠0),if_pos (by omega : (k+1)%2=0),if_pos (by omega : (k+1)%2=0),if_neg e,
    show (k+1)/2=k/2+1 by omega,show m-(k+1+1)/2=m-(k/2+1) by omega, pairs]
  exact ⟨(by intro g; cases g),high_zero _⟩

theorem shrink_end (m : Nat) : shrink m (2*m)=Scan.high (pairs m) := by
  rw [shrink,aphase,if_neg (by omega),spin,if_pos (by omega),
    show 2*m/2=m by omega,show m-(2*m+1)/2=0 by omega,zeros,List.append_nil]

theorem shrinking (l : m≤q) (u : q≤3*m) : short m q=shrink m (q-m) := by
  rw [short]
  split
  · rw [show q=m by omega,Nat.sub_self,aphase,if_neg (by omega)]
    rfl
  rfl

theorem generated (l : 3*m+1≤q) (u : q≤5*m+1) :
    short m q=turn m [false] (q-(3*m+1)) := by
  rw [short,if_neg (by omega),if_neg (by omega),if_pos u]

theorem original (l : 5*m+3≤q) :
    short m q=turn m [true,false] (q-(5*m+3)) := by
  rw [short,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem start (m i : Nat) : short m (span m i)=CTS.initial Duet.table (data m i) := by
  rw [original (by unfold span;omega),span,Nat.add_sub_cancel_left,turn_even]
  rfl

theorem finished (m : Nat) : CTS.halted (short m 0) := by
  rw [short,if_pos (by omega),aphase]
  split <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
