import Rule30.CanalClimbRelaySeam
import Rule30.CouplerClimbSource

/-! Fit one Climb switch to a reference Relay with both inputs low.
All other initial rows reuse this western half verbatim. -/

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

open Coupler.Climb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def rounds (m : Nat) := 16*m+11
def cycles (m : Nat) := 29*m+21
def port (m : Nat) := edge 0 (cycles m)+124
def start (m : Nat) := port m+16*↑(rounds m)-2
def splitAt (m : Nat) := 107*(cycles m:Int)+124

theorem clock (m : Nat) : 29*rounds m+17=16*cycles m := by unfold rounds cycles;omega
theorem frameEq (m : Nat) : start m+cut (rounds m)=splitAt m := by
  unfold start cut splitAt port edge
  have := clock m
  omega

def raw (p : Program) (m : Nat) (d b : Bool) (e : Row) :=
  view (p.seed d b e) (-start m)
def west (p : Program) (m : Nat) (c : Bool) :=
  fit (raw p m false false (fun _ => false)) 0 (cycles m) c
def board (p : Program) (m : Nat) (c d b : Bool) (e : Row) : Row := fun i =>
  if i<splitAt m then west p m c i else raw p m d b e i

variable (p : Program) (m : Nat) (c d b : Bool) (e : Row)

theorem eastern (u : Nat) (i : Int) (l : splitAt m+u≤i) :
    run (board p m c d b e) u i=run (raw p m d b e) u i := by
  apply light_cone
  intro j lo _
  exact if_neg (by omega)

theorem boundary (u : Nat) (h : u<16*cycles m) (a : Fin 2) :
    run (board p m c d b e) u (splitAt m+u+a.val)=
    run (west p m c) u (splitAt m+u+a.val) := by
  rw [eastern p m c d b e _ _ (by omega),west,preserved _ _ _ _ _ (by omega)
    _ (by unfold splitAt;omega),raw,raw,view_run,view_run,view,view]
  rw [show -start m+(splitAt m+u+a.val)=cut (rounds m)+u+a.val by
    have := frameEq m;omega]
  exact seam p d b e _ (by unfold rounds;omega) _ (by rw [clock];exact h) a

theorem western (u : Nat) (h : u≤16*cycles m) (i : Int) (l : i<splitAt m+u) :
    run (board p m c d b e) u i=run (west p m c) u i := by
  induction u generalizing i with
  | zero => rw [run,run,board,if_pos (by omega)]
  | succ u ih =>
    have g (j : Int) (a : j≤splitAt m+u+1) :
        run (board p m c d b e) u j=run (west p m c) u j := by
      by_cases z : j<splitAt m+u
      · exact ih (by omega) _ z
      let r : Fin 2 := ⟨(j-(splitAt m+u)).toNat,by omega⟩
      have w := boundary p m c d b e u (by omega) r
      rwa [show splitAt m+u+r.val=j by dsimp [r];omega] at w
    rw [run,run,step,step,g (i-1) (by omega),g i (by omega),g (i+1) (by omega)]

theorem ready : Arm (board p m c d b e) 0 (cycles m) c := by
  have r := armed (raw p m false false (fun _ => false)) 0 (cycles m) c
  constructor
  · intro j
    exact (western p m c d b e _ (by omega) _ (by unfold edge splitAt;omega)).trans (r.1 j)
  intro j hj
  exact (r.2 j hj).trans (western p m c d b e _ (by omega) _
    (by unfold edge splitAt;omega)).symm

end Rule30.CanalClimb.Relay
