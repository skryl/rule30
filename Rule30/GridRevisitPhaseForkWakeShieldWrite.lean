import Rule30.GridRevisitPhaseForkWakeShieldFinite
import Rule30.LampStopBorrowToggleWriteEntry

/-!
All unary instructions, including reset and set, can consume a bit
produced by the physical countdown. The register is ready 144 ticks
after the transfer. The same detector covers installation, execution
and shutdown and only reads high values when explicitly asked.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
open Subtract.Delay.Hold
open Subtract.Delay.Hold.Epoch
open LampStop.Borrow.Toggle
open Write (Op)
open HiddenTile.Restart (Past)
open HiddenFollow.Pair (Bits)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d : Bool} {v : List Op}

def load (x : Row) (j : Int) (p t : Nat) (d : Bool) (v : List Op) :=
  setup x j p t d (Write.Finite.west v)

def cutoff (t m : Nat) : Int :=
  -23-96*↑(12*m+6:Nat)-68-4*↑(Dense.mark (time t))

theorem west (x : Row) (j : Int) (p t : Nat) (d : Bool) (v : List Op) :
    Past (load x j p t d v) (cutoff t v.length) := by
  have a : Past (Switch.initial d (Write.Finite.west v))
      (-23-96*↑(12*v.length+6:Nat)-68) := by
    intro i l
    rw [Switch.initial,if_pos (by omega)]
    exact (Closed.fixed _ 6 (12*v.length+6)).underneath (j:=-23) (by omega) _ 17 i (by omega)
  intro i l
  unfold cutoff at l
  rw [load,setup,Switch.west _ (by omega)]
  exact a.underneath (j:=-4) (by omega) _ (Dense.mark (time t)) i l

theorem running (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (v : List Op) :
    Fits (run (load x j p t d v) (sample t 0)) (Write.Finite.install v (Station.bit k d)) := by
  rw [sample,Nat.mul_zero,Nat.add_zero,run_add]
  exact Write.Finite.enter (enter a d _)

theorem waiting (a : Fetch.Signal x j p (t+34*(8*k)) c) (l : s<sample t 0) :
    ¬Probe.detector.fires (run (load x j p t d v) s) := by
  by_cases h : s<arrive t
  · exact quiet a h
  rw [show s=arrive t+(s-arrive t) by omega,run_add]
  exact Write.Finite.quiet (enter a d _) _ (by unfold sample at l;omega)

theorem allTicks (a : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool)
    (v : List Op) (s : Nat) :
    let z := load x j p t d v
    Probe.detector.fires (run z s) ↔
      ∃n,∃l : n<v.length,s=report t n ∧ v[n]=.read ∧ run z (sample t n) (-19)=true := by
  dsimp only
  by_cases b : s<sample t 0
  · refine iff_of_false (waiting a b) ?_
    rintro ⟨n,_,e,_⟩
    unfold report sample at e;unfold sample at b;omega
  have e := Write.Finite.exact_time (running a d v) (s-sample t 0)
  rw [←run_add,Nat.add_sub_of_le (by omega : sample t 0≤s)] at e
  rw [e]
  constructor
  · rintro ⟨n,h,u,y,z⟩
    rw [←run_add,show sample t 0+288*n=sample t n by unfold sample;omega] at z
    exact ⟨n,h,by unfold report sample;unfold sample at b u;omega,y,z⟩
  rintro ⟨n,h,u,y,z⟩
  refine ⟨n,h,by unfold report sample at u;unfold sample;omega,y,?_⟩
  rwa [←run_add,show sample t 0+288*n=sample t n by unfold sample;omega]

def board (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (v : List Op) :=
  load (Distance.Alarm.cropped a b c n r [] (fun _=>false)) (Distance.point n)
    (Distance.phase n) (Distance.nominal n) d v

theorem exteriors (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (v : List Op) :
    let z := board a b c n r d v
    let t := Distance.nominal n
    Past z (cutoff t v.length) ∧
    ∀i,Distance.Alarm.wall n r≤i+Switch.shift (station (Distance.point n) t) (time t) → z i=false := by
  refine ⟨west _ _ _ _ _ _,?_⟩
  intro i l
  have q : Distance.point n≤0 := by unfold Distance.point Half.source;omega
  have u : Distance.point n≤i+Switch.shift (station (Distance.point n) (Distance.nominal n))
      (time (Distance.nominal n)) := by unfold Distance.Alarm.wall at l;omega
  rw [board,load,setup,Switch.east _ (by unfold station port at u ⊢;omega),
    Shield.east u,Distance.Alarm.cropped,if_neg (by omega)]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
