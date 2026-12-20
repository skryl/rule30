import Rule30.TrackSpoolHeraldTurn

/-! Soundness and completeness for arbitrarily many controller
operations. Reports are impossible throughout infinite computations.
The monitor is fed successive source pops, not Rule 30 ticks. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
open Weave.Counter (Safe)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word} {s : Mode}

theorem awake (f : Frames a c w u) : w≠[] :=
  a.active c (represents a c f)

include ne

theorem sound (safe : Safe c w) (f : Frames a c w u) (e : s≠hit)
    (r : Rings s (cfg (a.program c) false u)) :
    Halts (Track.step c) (·=[]) w := by
  obtain ⟨n,z⟩ := r
  induction n using Nat.strongRecOn generalizing w u s with
  | ind n ih =>
    have g : Ready c w := safe 0 (awake a c f)
    obtain ⟨k,d,q⟩ := transition a c ne g f e
    split at q
    next h => exact ⟨1,by rw [iterateSource,iterateSource,Track.step,h]⟩
    obtain ⟨p,v,l,t⟩ := q
    have m : k<n := by
      apply Nat.lt_of_not_ge
      intro b
      have z' := later b z
      rw [p] at z'
      contradiction
    rw [←Nat.add_sub_of_le (Nat.le_of_lt m),add,p,t] at z
    obtain ⟨j,b⟩ := ih (n-k) (by omega) (fun i => safe (i+1)) l (by decide) z
    exact ⟨j+1,b⟩

theorem complete (safe : Safe c w) (f : Frames a c w u) (e : s≠hit)
    (h : Halts (Track.step c) (·=[]) w) :
    Rings s (cfg (a.program c) false u) := by
  obtain ⟨n,z⟩ := h
  induction n generalizing w u s with
  | zero => exact False.elim (awake a c f z)
  | succ n ih =>
    have g : Ready c w := safe 0 (awake a c f)
    obtain ⟨k,_,q⟩ := transition a c ne g f e
    split at q
    · exact ⟨k,q⟩
    obtain ⟨p,v,l,t⟩ := q
    rw [shift _ _ k,p,t]
    exact ih (fun i => safe (i+1)) l (by decide) z

theorem detects (safe : Safe c w) (f : Frames a c w u) (e : s≠hit) :
    Rings s (cfg (a.program c) false u) ↔ Halts (Track.step c) (·=[]) w :=
  ⟨sound a c ne safe f e,complete a c ne safe f e⟩

theorem exhaustion (safe : Safe c w) (f : Frames a c w u) :
    Halts CTS.next CTS.halted (cfg (a.program c) false u) ↔
      Halts (Track.step c) (·=[]) w :=
  bridge c (a.program c) (a.Represents c)
    (fun _ _ r => a.nonempty c r) (fun _ _ r => a.active c r)
    (fun _ _ g r => a.simulate c ne g r) safe (represents a c f) (awake a c f)

theorem iff_empty (safe : Safe c w) (f : Frames a c w u) (e : s≠hit) :
    Rings s (cfg (a.program c) false u) ↔ Halts CTS.next CTS.halted (cfg (a.program c) false u) :=
  (detects a c ne safe f e).trans (exhaustion a c ne safe f).symm

end Rule30.TrackSpool.Herald
