import Rule30.ForwardWaveScan

/-!
No free-running observer clock is required to read a Queue start.
A finite word on one moving ray initiates physical 01 scans. A one-way
auxiliary message can follow them to successive first collisions, read
every digit, and then reach every higher tap in order. The enable,
visited bits, activation and tint belong to the reader, not the Rule 30
state. The cells performing the collisions are ordinary Rule 30 cells.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)

structure Begin (p : Program) (w : Word) (j s : Nat) : Prop where
  positive : 0<s
  index : launch 0 w+s=2^j

variable {p : Program} {w v : Word} {s t j n : Nat}

theorem Begin.hit (h : Begin p w j s) : install p w j s := by
  apply installed.mpr
  exact ⟨0,by rw [h.index];simp⟩

theorem Begin.fresh (h : Begin p w j s) (e : t<s) : ¬ arrive p w j t := by
  intro u
  have z := Nat.le_of_dvd (show 0<launch 0 w+t by simp [launch];omega) (arrives.mp u)
  have := h.index
  omega

theorem Begin.forward (h : Begin p w j s) :
    First p w j s (s+2^j) ∧ Begin p w (j+1) (s+2^j) := by
  exact ⟨meet h.hit.1,by
    have := h.positive
    refine ⟨Nat.lt_of_lt_of_le this (Nat.le_add_right ..),?_⟩
    rw [←Nat.add_assoc,h.index,Nat.pow_succ];omega⟩

theorem Begin.polarity (h : Begin p w j s) (n : Nat) :
    arrive p w j (s+2^j*n) ∧
    flags p w (s+2^j*n) (station p j)=decide (n%2=0) := by
  refine ⟨(cadence h.hit _).mpr (Nat.dvd_mul_right _ _),?_⟩
  have e : launch 0 w+(s+2^j*n)=2^j*(n+1) := by
    rw [←Nat.add_assoc,h.index,Nat.mul_succ];omega
  simp only [(literal p e).1,show ((n+1)%2=1)=(n%2=0) from propext (by omega)]

theorem Scan.progress (h : Scan p w s v t) : s<t := by
  induction h with
  | finish h => exact h.choose_spec.relay.1
  | more h _ ih => exact Nat.lt_trans h.choose_spec.relay.1 ih

/-- Exact tape, then an extra zero and a terminal handoff to a never-before
visited collision ray. Higher receivers remain available without a bound. -/
theorem correct (p : Program) (w : Word) :
    ∃ t, Scan p w 1 (w++[false]) t ∧ Begin p w (3*w.length+4) t ∧
      ∀ v u, Scan p w 1 v u → v=w++[false] ∧ u=t := by
  obtain ⟨t,h,g⟩ := scan p (start w)
  rw [Nat.zero_add] at g
  exact ⟨t,h,⟨Nat.lt_trans Nat.zero_lt_one h.progress,g⟩,fun _ _ u => u.unique h⟩

end Rule30.ForwardWave
