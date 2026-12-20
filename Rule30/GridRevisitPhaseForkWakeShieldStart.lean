import Rule30.GridRevisitPhaseForkWakeShieldFlight
import Rule30.GridRevisitPhaseForkWakeShieldRelay
import Rule30.GridRevisitPhaseForkWakeShieldTail

/-!
An unconditionally watched receiver. No bit of the pulse, the
countdown or the future program is used to choose the number of
relays. Up to the first register record the same detector stays
silent for every possible western program.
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
open Subtract.Delay.Hold.Dense (pivot mark)

def station (j : Int) (t : Nat) := port j (count t)
def offset (p t : Nat) := phase p (count t)
def time (t : Nat) := due t (count t)
def arrive (t : Nat) := mark (time t)+17

def setup (x : Row) (j : Int) (p t : Nat) (d : Bool) (y : Row) :=
  Switch.mount (relay x j p (count t)) (station j t) (offset p t) (time t) d y

variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d : Bool}

theorem ready (x : Row) (j : Int) (p t : Nat) : Ready (Dense.mount x j p t) j p t := by
  obtain ⟨q,u,_⟩ := Subtract.placed x j p t
  constructor
  · intro i l
    rw [Dense.mount,if_neg (by unfold pivot;rw [show width false=3261 from rfl];omega)]
    exact q i l
  intro i l
  rw [Dense.mount,if_neg (by unfold pivot;omega)]
  exact u i l

theorem windowAt (e : Probe.detector.fires (run (Switch.mount x j p t d y) s))
    (l : s+32≤mark t) : Match (frame (Dense.mount x j p t) s) (j+↑t-898-↑s) := by
  rw [Probe.fires] at e
  intro i v
  rw [show j+↑t-898-↑s+↑i= -36+↑i-↑s+Switch.shift j t by
    unfold Switch.shift mark pivot;omega,←Switch.copied _ _ (by omega),frame,Int.sub_add_cancel]
  exact e ⟨i,v⟩

theorem quiet (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (l : s<arrive t) : ¬Probe.detector.fires (run (setup x j p t d y) s) := by
  have a := transmitted g (count t)
  let J := station j t
  let T := time t
  let P := offset p t
  let r := relay x j p (count t)
  let z := Dense.mount r J P T
  have q : Ready z J P T := ready _ _ _ _
  unfold setup
  unfold arrive at l
  by_cases b : s+32≤mark (time t)
  · intro e
    have w := windowAt e b
    by_cases f : s<time t
    · have ext : ∀i,port j (count t)≤i → z i=r i := fun i m => Dense.east i m
      have u : Fetch.Signal z j p (t+34*(8*k)) c := by
        apply Table.transport g
        intro i h
        rw [ext _ (by unfold port;omega)]
        exact east h
      exact idle u ((installed x j p (count t)).copy ext) q.high
        (by unfold count;omega) f rfl w
    exact q.clear (Table.transport a (fun i h => Dense.east i h))
      (by omega) (by unfold mark at b;unfold T;omega) rfl w
  by_cases f : s≤mark (time t)
  · exact near (fun i h => Switch.idle a i (by unfold date;omega))
      (Switch.prepared a) (by unfold time at b;omega) f
  have w := bridge (d:=d) (y:=y) (Switch.prepared a) (Switch.pressure a)
    (s:=s-mark (time t)) (by omega)
  rw [←run_add,show mark (due t (count t))+(s-mark (time t))=s by unfold time at *;omega] at w
  exact w

theorem enter (g : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (y : Row) :
    Fits (run (setup x j p t d y) (arrive t)) (face (pulse true (decide (0<k) ^^ d) 1) y) :=
  Switch.enter (transmitted g (count t)) d y

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
