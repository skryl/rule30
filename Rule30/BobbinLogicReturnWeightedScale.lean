import Rule30.BobbinLogicReturnWeightedRead

/-! Install an arbitrary prescribed transformation between two
matches. The two operands supply their own flanks, with no writes
to the central register except those of the running source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open Drift (Sends)
set_option Elab.async false

def clock (s : Tape) := List.replicate s.length (2:Digit)
def sendL (s u : Tape) := Drift.convert (clock s) s u
def sendR (t v : Tape) := Drift.convert t (clock t) v
def track (u z v : Tape) := State.mk 2 (u++z++v)

theorem applied {s x t y : Tape} (a : Sends s x t y) (u v : Tape) :
    turns (track (sendL s u) x (sendR t v)) s.length=track u y v := by
  have e : s.length=t.length := (Action.length x s).symm.trans (congrArg List.length a.1)
  have g : (clock s).length=s.length := List.length_replicate ..
  have z : clock t=clock s := by rw [clock,clock,e]
  have l : Sends (clock s) (sendL s u) s u := Drift.realizes _ _ _ g
  have r : Sends t (sendR t v) (clock s) v := by
    rw [←z]
    exact Drift.realizes _ _ _ (List.length_replicate ..).symm
  have f := (l.join a).join r
  have k : (2:Digit)::clock s=clock s++[2] := by
    unfold clock
    rw [← List.replicate_succ]
    exact List.replicate_append_replicate.symm
  have b := Scale.closes (i:=clock s) (p:=2) (q:=2)
    (a:=sendL s u++x++sendR t v) (by rw [f.1];exact k)
  rw [g,f.2] at b
  exact b

def timesFive := [0,2] ++ Tail.jump ++ [4]

theorem multiply (n : Nat) :
    Sends timesFive (Reel.ticks 0 n) timesFive (Reel.ticks 0 (5*n)) := by
  have a : Sends [0,2] [0] [0,2] [2] := ⟨rfl,rfl⟩
  have b : Sends [4] [2] [4] [0] := ⟨rfl,rfl⟩
  have g := (a.thenRun Tail.five).thenRun (Reel.copies b 5)
  rw [Reel.ticks,Reel.ticks,Action.rep.mul]
  exact Scale.copies g n

def timesL (u : Tape) := sendL timesFive u
def timesR (m : Nat) (v : Tape) := sendR timesFive (Reel.ticks 0 m ++ v)

theorem transform (u v : Tape) (n m : Nat) :
    turns (state (timesL u) n (timesR m v)) 40=state u (5*n+m) v := by
  have h := applied (multiply n) u (Reel.ticks 0 m++v)
  rw [show timesFive.length=40 by rfl] at h
  simpa only [state,mid,timesL,timesR,track,Reel.ticks_add,List.append_assoc] using h

theorem lengths (u v : Tape) (m : Nat) :
    (timesL u).length≤480000+5*u.length ∧
    (timesR m v).length≤480000+5*(m+v.length) := by
  have l := Drift.size (clock timesFive) timesFive u rfl
  have r := Drift.size timesFive (clock timesFive) (Reel.ticks 0 m++v) rfl
  rw [List.length_append,Reel.ticks_size] at r
  exact ⟨l,r⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
