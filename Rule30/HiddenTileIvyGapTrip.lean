import Rule30.HiddenTileIvyFalling
import Rule30.HiddenTileIvyGapResult

/-! The same four taps see a single exhaustion after a payload
of unbounded length. Only the comparison lag changes with the
length of the control cycle. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (line Ended oneTrip)
open Literal (Starts)
open Twig (state)
variable {x : Row} {n : Nat} {c b : Bool}

theorem Loaded.pulses (g : Loaded x n c b) : Pulses (run x) (slot n c b) := by
  intro k u h
  rw [←trace]
  exact (Starts.scheduled g).signals k u h

theorem Loaded.check (g : Loaded x n c b) :
    Compares (run x) (span n) (slot n c b) :=
  (Starts.scheduled g).compare (repeats n c) (trace x)

theorem Loaded.trip (g : Loaded x n c b) (t : Nat) :
    Ivy.trip (run x) (span n) t ↔
      (b=false ∧ t=24616) ∨ (b=true ∧ c=false ∧ t=period*last n+24616) := by
  have e (k : Nat) : slot n c b k=0 ↔ line (program n c) [b] k=[] := by
    rw [←(source n c b k).2,(source n c b k).1.empty]
    rfl
  rw [g.pulses.tripAt g.check]
  simp only [ne_eq,e,exhausted]
  unfold span period
  constructor
  · rintro ⟨k,rfl,h,i,j⟩
    cases b <;> cases c <;> simp at * <;> omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨0,by simp⟩
  exact ⟨last n,by simp⟩

theorem Loaded.uniqueTrip (g : Loaded x n c b) :
    oneTrip (run x) (span n) ↔ Halts CTS.next CTS.halted (CTS.initial (program n c) [b]) := by
  constructor
  · rintro ⟨t,h,_⟩
    exact g.halts.mp ⟨_,by rw [Fifo.loss,h.1.2.2,h.1.1];decide⟩
  rintro ⟨k,h⟩
  rcases (exhausted n c b k).mp h with ⟨rfl,_⟩|⟨rfl,rfl,_⟩
  · simp [oneTrip,g.trip]
  simp [oneTrip,g.trip]

end Rule30.HiddenTile.Ivy.Gap
