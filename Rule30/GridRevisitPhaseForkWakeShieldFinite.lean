import Rule30.GridRevisitPhaseForkWakeShieldProgram
import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochStationFinite

/-!
The finite variant has fixed alternating and zero exteriors. The
detector is observed at every tick from time zero through the entire
infinite continuation, including after the last command.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

open Subtract.Delay.Hold
open Subtract.Delay.Hold.Epoch
open HiddenFollow.Pair (Bits)
open HiddenTile.Restart (Past)
open Probe (Script)

def install (x : Row) (j : Int) (p t : Nat) (d : Bool) (g : Script) (m : Nat) :=
  setup x j p t d (Station.Finite.endRow (pad g) (1+3*m))

variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d b : Bool} {g : Script}

theorem finite (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script) (m : Nat) :
    Resume.Finite.At (run (install x j p t d g m) (arrive t)) (ops g)
      (!(Station.bit k d)) (1+3*m+1) 2 :=
  Station.Finite.enter (transmitted a (count t)) d (pad g) (1+3*m)

theorem read (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script)
    (l : n≤m) :
    run (install x j p t d g m) (sample t n) (-19)=Probe.state g (Station.bit k d) n := by
  have w := Resume.Finite.register (finite a d g m) (144+288*n) (2+3*n) (by omega) (by omega)
  rwa [←run_add,show arrive t+(144+288*n)=sample t n by unfold sample;omega,
    state,Probe.computes] at w

theorem exact_time (a : Fetch.Signal x j p (t+34*(8*k)) c)
    (d : Bool) (g : Script) (m s : Nat) :
    Probe.detector.fires (run (install x j p t d g m) s) ↔
      ∃n,n<m ∧ s=report t n ∧ g n=.read ∧ Probe.state g (Station.bit k d) n=true := by
  by_cases w : s<arrive t
  · refine iff_of_false (quiet a w) ?_
    rintro ⟨n,_,e,_⟩
    unfold report sample at e;omega
  have z := Resume.Finite.probe (finite a d g m) (s-arrive t)
  rw [←run_add,Nat.add_sub_of_le (by omega : arrive t≤s)] at z
  rw [z]
  constructor
  · rintro ⟨u,h,l,r⟩
    obtain ⟨n,p,q⟩ := (triggers _ _ _).mp r
    exact ⟨n,by omega,by unfold report sample;omega,q⟩
  rintro ⟨n,v,l,r⟩
  exact ⟨2+3*n,by omega,by unfold report sample at l;omega,(triggers _ _ _).mpr ⟨n,rfl,r⟩⟩

def board (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (g : Script) (m : Nat) :=
  install (Distance.Alarm.cropped a b c n r [] (fun _=>false)) (Distance.point n)
    (Distance.phase n) (Distance.nominal n) d g m

theorem exteriors (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (g : Script) (m : Nat) :
    let z := board a b c n r d g m
    let t := Distance.nominal n
    Past z (Station.Finite.limit (time t) (1+3*m)) ∧
    ∀i,Distance.Alarm.wall n r≤i+Switch.shift (station (Distance.point n) t) (time t) → z i=false := by
  refine ⟨Station.Finite.west _ _ _ _ _ _ _,?_⟩
  intro i l
  have q : Distance.point n≤0 := by unfold Distance.point Half.source;omega
  have u : Distance.point n≤i+Switch.shift (station (Distance.point n) (Distance.nominal n))
      (time (Distance.nominal n)) := by unfold Distance.Alarm.wall at l;omega
  rw [board,install,setup,Switch.east _ (by unfold station port at u ⊢;omega),
    east u,Distance.Alarm.cropped,if_neg (by omega)]

theorem distance (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (g : Script) (m s : Nat) :
    Probe.detector.fires (run (board a b c n r d g m) s) ↔
      ∃i,i<m ∧ s=report (Distance.nominal n) i ∧ g i=.read ∧
        Probe.state g (Station.bit (Distance.count a b n r) d) i=true :=
  exact_time (Distance.Alarm.signal a b c n r [] (fun _ => false)) d g m s

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
