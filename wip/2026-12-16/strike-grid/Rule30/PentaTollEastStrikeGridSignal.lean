import Rule30.PentaTollEastStrikeGridCycle

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! An all-tick test at fixed coordinates. A second occurrence
113211 ticks later rules out every possible start in the part
of the return that the individual-word estimates do not cover. -/

def mark (x : Row) (t : Nat) := Strike.alarm.fires (run x t)
def pair (x : Row) (t : Nat) := mark x t ∧ mark x (t+113211)

variable {x : Row} {t : Nat} {b : Bool}

theorem primaryAt (z : Zone (run x 69537) b) (l : 69537≤t) (u : t<182767) :
    mark x t ↔ t=70515 ∧ b=true := by
  have a := z.primary (t:=t-69537) (by omega)
  rw [←run_add,show 69537+(t-69537)=t by omega,show t-69537=978 ↔ t=70515 by omega] at a
  exact a

theorem markerAt (z : Zone (run x 69537) b) (l : 182767≤t) (u : t<505633) :
    mark x t ↔ t=183726 := by
  have a := z.secondary (t:=t-69537) (by omega) (by omega)
  rw [←run_add,show 69537+(t-69537)=t by omega,
    show t-69537=114189 ↔ t=183726 by omega] at a
  exact a

theorem thisCycle (h : Two.Feedback.Five.Held x supply 1) (u : t<524288) :
    pair x t ↔ t=70515 ∧ run x 69108 168=true := by
  have z : Zone (run x 69537) (run x 69108 168) := every h 0
  constructor
  · rintro ⟨a,d⟩
    by_cases e : t<69537
    · have := ((primaryAt z (by omega) (by omega)).mp d).1
      omega
    by_cases v : t<182767
    · exact (primaryAt z (by omega) v).mp a
    by_cases w : t<505633
    · have r := (markerAt z (by omega) w).mp a
      have := (markerAt z (by omega) (by omega)).mp d
      omega
    have p := runs h 1
    have q : Zone (run (run x 524288) 69537) (run (run x 524288) 69108 168) := every p 0
    have g : mark (run x 524288) (t+113211-524288) := by
      rw [mark,←run_add,show 524288+(t+113211-524288)=t+113211 by omega]
      exact d
    have := ((primaryAt q (by omega) (by omega)).mp g).1
    omega
  rintro ⟨rfl,p⟩
  exact ⟨(primaryAt z (by decide) (by decide)).mpr ⟨rfl,p⟩,
    (markerAt z (by decide) (by decide)).mpr rfl⟩

theorem atOffset (h : Two.Feedback.Five.Held x supply 1) (k : Nat) (u : t<524288) :
    pair x (524288*k+t) ↔ t=70515 ∧ run x (524288*k+69108) 168=true := by
  rw [pair,mark,mark,Nat.add_assoc,run_add x _ t,run_add x _ (t+113211),
    run_add x _ 69108]
  exact thisCycle (runs h k) u

theorem allTicks (h : Two.Feedback.Five.Held x supply 1) (t : Nat) :
    pair x t ↔ ∃k,t=524288*k+70515 ∧ run x (524288*k+69108) 168=true := by
  constructor
  · intro z
    let k := t/524288
    have u := atOffset (t:=t%524288) h k (by omega)
    rw [show 524288*k+t%524288=t by unfold k;omega] at u
    obtain ⟨a,b⟩ := u.mp z
    exact ⟨k,by unfold k;omega,b⟩
  rintro ⟨k,rfl,b⟩
  exact (atOffset h k (by decide : 70515<524288)).mpr ⟨rfl,b⟩

end Rule30.Penta.Toll.East.StrikeGrid
