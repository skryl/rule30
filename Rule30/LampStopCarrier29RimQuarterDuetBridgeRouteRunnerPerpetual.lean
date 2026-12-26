import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCarriers

/-! Every debit supply is exactly recurrent under the
quiet carrier. Sampling the very same physical orbit at an earlier
phase yields an untruncated counter, even beyond zero. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West carrier preload prep)

variable {x : Row} {s t : RingScan.Tape} {n p q k d : Nat} {u : List Op}

theorem rollLoad (u : List Op) (s : RingScan.Tape) :
    roll 0 (Feedback.load u s)=Feedback.load u (roll 0 s) := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [Feedback.load,Feedback.load,←ih]
    cases d with
    | write b => exact rollPrep (t:=573) (Logic.pass b) (by decide) _
    | charge => exact rollPrep (t:=344) usePass (by decide) _

theorem rollInstall (u : List Op) (s : RingScan.Tape) :
    roll 0 (install u s)=install u (roll 0 s) := by
  unfold install Pilot.setup Pilot.pad Pilot.load Feedback.close
  rw [rollStrip firstPass,rollPrep secondPass (by decide),rollPrep pilotPass (by decide),
    rollLoad,rollPrep releasePass (by decide)]

theorem rollDebit (u : List Op) (d : Nat) (s : RingScan.Tape) :
    roll 0 (debit u d s)=debit u d (roll 0 s) := by
  rw [debit,rollInstall,shiftPreload (q:=0) (by omega)];rfl

theorem unique (e : s=debit u d s) (f : t=debit u d t) : s=t := by
  have a (j : Nat) : Agree s t j := by
    induction j with
    | zero => intro i l;omega
    | succ j ih =>
      intro i l
      rw [e,f]
      exact localDebit ih u d i (by unfold width;omega)
  funext i
  exact a (i+1) i (Nat.lt_succ_self _)

theorem recurrent (u : List Op) (d : Nat) :
    roll 0 (supply u d)=supply u d := by
  apply unique _ (returnTape u d)
  conv => lhs;rw [returnTape]
  exact rollDebit _ _ _

theorem periodicTail (u : List Op) (d j : Nat) :
    preload (carrier 0 (29*j)) (supply u d)=supply u d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : carrier 0 (29*(j+1))=carrier 0 29 ++ carrier 0 (29*j) := by
      apply List.ext_getElem (by simp [carrier];omega)
      intro i l g
      by_cases v : i<29
      · rw [List.getElem_append_left (by simp [carrier,v])]
        simp only [carrier,List.getElem_map,List.getElem_range]
      rw [List.getElem_append_right (by simp [carrier];omega)]
      simp only [carrier,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
      apply clock_congr
      omega
    rw [h,splitPreload,ih]
    exact recurrent u d

theorem returnInstall (u : List Op) (d : Nat) :
    supply u d=install u (supply u d) := by
  have h := returnTape u d
  rw [debit,periodicTail] at h
  exact h

theorem independent (u : List Op) (p q : Nat) :
    supply u p=supply u q :=
  unique (u:=u) (d:=0) (returnInstall u p) (returnInstall u q)

/-- No valid-prefix restriction. The counter date is the old count
plus the charges so far, relative to the untaxed clock. -/
theorem perpetual (h : Machine x n k (supply u d)) (j : Nat) :
    Machine (frame x (time u*j)) (n+width u*j) (k+cost u true*j) (supply u d) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    rw [returnInstall u d] at ih
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc n,
      ←Nat.add_assoc k,Ruler.add]
    exact (update ih).2

theorem visit (h : Machine x n k (supply u d)) (j : Nat) :
    Machine (frame x (time u*j+29*(k+cost u true*j)))
      (n+width u*j) 0 (supply u d) := by
  have y := perpetual h j
  have q := y.live
  rw [show 29*(k+cost u true*j)=29*(k+cost u true*j)+29*0 by omega] at q
  rw [Ruler.add]
  apply Rearm.common y.space q
  rw [periodicTail]
  exact y.west

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
