import Rule30.CopperGuardBoundaryQuiet
/-!
A single-cell diagnostic flip can be made at either of two
consecutive ticks on a rightgoing ray. If the next ray east
is low on the first tick, the two diagnostics agree along the
ray forever and disagree one step behind it forever.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

abbrev Film := Nat → Row
def actual (x : Row) : Film := run x
def trial (x : Row) (s : Nat) (i : Int) : Film := fun t =>
  if t<s then run x t else run (Copper.flip (run x s) i) (t-s)

variable {x : Row} {s t d : Nat} {i : Int}

theorem later (x : Row) (s : Nat) (i : Int) (t : Nat) :
    trial x s i (s+t)=run (Copper.flip (run x s) i) t := by
  rw [trial,if_neg (by omega),Nat.add_sub_cancel_left]

theorem change (x : Row) (s : Nat) (i : Int) :
    Rightmost (Copper.flip (run x s) i) (run x s) i := by
  constructor
  · rw [Copper.flip,if_pos rfl]
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro k e
  rw [Copper.flip,if_neg (by omega)]

theorem earlier (x : Row) (h : i+↑d=0) (l : t<d) :
    run (Copper.flip x i) t 0=run x t 0 := by
  have a := (Ruler.front (change x 0 i) t).2 (-↑t) (by omega)
  simpa only [run,frame,show -↑t+(↑t:Int)=0 by omega] using a

theorem contrast (x : Row) (h : i+↑d=0) :
    run (Copper.flip x i) d 0≠run x d 0 := by
  simpa only [frame,h,run] using (Ruler.front (change x 0 i) d).1

theorem adjacent (f : x (i+1)=false) :
    Rightmost (step (Copper.flip x i)) (Copper.flip (step x) (i+1)) i := by
  constructor
  · rw [step,Copper.flip,if_neg (by omega),Copper.flip,if_pos rfl,
      Copper.flip,if_neg (by omega),Copper.flip,if_neg (by omega),step,f]
    exact (show ∀ a b : Bool,localRule a (!b) false≠localRule a b false by decide) _ _
  intro k h
  by_cases l : k=i+1
  · subst k
    rw [step,Int.add_sub_cancel,Copper.flip,if_pos rfl,Copper.flip,if_neg (by omega),
      Copper.flip,if_neg (by omega),Copper.flip,if_pos rfl,step,Int.add_sub_cancel]
    exact (show ∀ a b c : Bool,localRule (!a) b c= !(localRule a b c) by decide) _ _ _
  rw [step,Copper.flip,if_neg (by omega),Copper.flip,if_neg (by omega),
      Copper.flip,if_neg (by omega),Copper.flip,if_neg (by omega),step]

theorem nextBit (f : run x s (i+1)=false) (h : i+↑d=0) :
    trial x s i (s+d+1) 0≠trial x (s+1) (i+1) (s+d+1) 0 := by
  rw [show s+d+1=s+(d+1) by omega,later,show s+(d+1)=s+1+d by omega,later,
    show d+1=1+d by omega,run_add]
  simpa only [frame,h,run] using (Ruler.front (adjacent f) d).1

end Rule30.Copper.GuardLock
