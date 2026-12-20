import Rule30.GridRevisitPhaseForkWakeShieldStart
import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochStationOrbit

/-!
One fresh zero-test bit enters an arbitrary stationary program.
A leading hold keeps the transfer from being mistaken for READ.
The fixed detector covers all ticks, including preparation.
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
open LampStop.Borrow
open Probe (Script)

def pad (g : Script) : Program
  | 0 => false
  | n+1 => Probe.compile g n

def ops (g : Script) := Epoch.Station.prepend (pad g)
def sample (t n : Nat) := arrive t+144+288*n
def report (t n : Nat) := sample t n+96
def stream (x : Row) (j : Int) (p t : Nat) (d : Bool) (g : Script) :=
  setup x j p t d (Station.target (pad g))

variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d b : Bool} {g : Script}

theorem state (g : Script) (b : Bool) (n : Nat) :
    Toggle.value (ops g) (!b) (2+n)=Toggle.value (Probe.compile g) b n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [ show 2+n.succ=2+n+1 by omega,Toggle.value,ih,Toggle.value,show 2+n=n+1+1 by omega,
      ops,Epoch.Station.prepend,pad]

theorem triggers (g : Script) (b : Bool) (m : Nat) :
    Toggle.value (ops g) (!b) m=true ∧ ops g m=true ∧ ops g (m+1)=true ↔
      ∃n,m=2+3*n ∧ g n=.read ∧ Probe.state g b n=true := by
  cases m with
  | zero =>
    rw [show ops g (0+1)=false from rfl]
    simp;intro i;omega
  | succ m =>
    cases m with
    | zero =>
      rw [show ops g 1=false from rfl]
      simp;intro i;omega
    | succ m =>
      rw [show m+1+1=2+m by omega,state,show ops g (2+m)=Probe.compile g m by
          rw [show 2+m=m+1+1 by omega];rfl,
          show ops g (2+m+1)=Probe.compile g (m+1) by rw [show 2+m=m+1+1 by omega];rfl,
          Probe.adjacent]
      constructor
      · rintro ⟨h,n,rfl,e⟩
        exact ⟨n,rfl,e,by rwa [←Probe.computes]⟩
      rintro ⟨n,h,e,v⟩
      rw [show m=3*n by omega,Probe.computes]
      exact ⟨v,n,rfl,e⟩

theorem live (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script) :
    Resume.At (run (stream x j p t d g) (arrive t)) (ops g) (!(Station.bit k d)) 2 :=
  Station.join (transmitted a (count t)) d (pad g)

theorem raw (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script) (n : Nat) :
    run (stream x j p t d g) (sample t n) (-19)=Probe.state g (Station.bit k d) n := by
  have w := Resume.register (live a d g) (144+288*n) (2+3*n) (by omega)
  rwa [←run_add,show arrive t+(144+288*n)=sample t n by unfold sample;omega,
    state,Probe.computes] at w

theorem alarm (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script) (s : Nat) :
    Probe.detector.fires (run (stream x j p t d g) s) ↔
      ∃n,s=report t n ∧ g n=.read ∧ Probe.state g (Station.bit k d) n=true := by
  by_cases w : s<arrive t
  · refine iff_of_false (quiet a w) ?_
    rintro ⟨n,e,_⟩
    unfold report sample at e;omega
  have z := Resume.probe (live a d g) (s-arrive t)
  rw [←run_add,Nat.add_sub_of_le (by omega : arrive t≤s)] at z
  rw [z]
  constructor
  · rintro ⟨m,l,r⟩
    obtain ⟨n,p,h⟩ := (triggers _ _ _).mp r
    exact ⟨n,by unfold report sample;omega,h⟩
  rintro ⟨n,l,r⟩
  exact ⟨2+3*n,by unfold report sample at l;omega,(triggers _ _ _).mpr ⟨n,rfl,r⟩⟩

theorem physical (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (g : Script) (s : Nat) :
    let z := stream x j p t d g
    Probe.detector.fires (run z s) ↔
      ∃n,s=report t n ∧ g n=.read ∧ run z (sample t n) (-19)=true := by
  simp only [raw a,alarm a]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
