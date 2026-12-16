import Rule30.TrackQuorumSignal

/-! The same one-bit register and period-three output rule as the
two-picture schedule. Each authentic candidate reports at the last
strobe of its block. An intervening high disarms the register. -/
namespace Rule30.TrackQuorum.Fast
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead.Serial (proposal ready alarm fires report)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {z w : Word} {t : Nat}

theorem interior (r : ready p z) :
    Phase.trial p ((Queue.code p).row w) (proposal z) ↔
      ∀u,first z<u → u<last z → signal p ((Queue.code p).row w) u=false := by
  constructor
  · intro h u a b
    apply Bool.eq_false_iff.mpr
    intro y
    have e := (classify y).2
    rw [labelWithin (Nat.le_of_lt a) (Nat.le_of_lt b)] at e
    have m : u∈dates p z := by
      rcases e with d|d|d
      · omega
      · omega
      exact d
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp m
    rw [read w r l] at y
    have f := h.2 i l
    exact Bool.false_ne_true (f.symm.trans y)
  intro h
  refine ⟨r,fun i l => ?_⟩
  obtain ⟨a,b,_⟩ := dayBounds p z i
  exact (read w r l).symm.trans (h _ a b)

theorem process (g : Phase.trial p ((Queue.code p).row w) (proposal z)) :
    alarm (signal p ((Queue.code p).row w)) (last z) := by
  obtain ⟨a,b,c⟩ := order z
  have r : ready p z := g.1
  exact ⟨c,marker w r (.inr rfl),first z,a,b,marker w r (.inl rfl),(interior r).mp g⟩

theorem finish (g : signal p ((Queue.code p).row w) t=true) (h : t%3=2) :
    t=last (label t) := by
  rcases (classify g).2 with a|a|a
  · have := order (label t)
    omega
  · exact a
  have := middle a
  omega

theorem start (g : signal p ((Queue.code p).row w) t=true) (h : t%3=0) :
    t=first (label t) := by
  rcases (classify g).2 with a|a|a
  · exact a
  · have := order (label t)
    omega
  have := middle a
  omega

theorem recover (g : alarm (signal p ((Queue.code p).row w)) t) :
    t=last (label t) ∧ Phase.trial p ((Queue.code p).row w) (proposal (label t)) := by
  obtain ⟨a,b,s,c,d,e,f⟩ := g
  have r := (classify b).1
  have h := finish b a
  have u : s≤first (label t) := by
    by_cases l : s≤first (label t)
    · exact l
    have y : label s=label t := labelWithin (by omega) (by omega)
    have k := start e d
    rw [y] at k
    omega
  refine ⟨h,(interior r).mpr (fun i l m => f i (by omega) (by omega))⟩

theorem exactAt (p : CTS.Program) (w : Word) (t : Nat) :
    fires (signal p ((Queue.code p).row w)) t=true ↔
      t=last (label t) ∧ TrackPairRead.fits (CTS.initial p w) (proposal (label t)) := by
  rw [report,←TrackPairRead.verified,←Phase.equivalent]
  exact ⟨recover,fun h => h.1.symm ▸ process h.2⟩

end Rule30.TrackQuorum.Fast
