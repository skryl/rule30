import Rule30.HiddenTileIvyFifoLanding
import Rule30.HiddenTileIvyGapTrip

/-! The same five stationary taps work for every gap size,
including the cycle that renews indefinitely. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (line)
variable {x : Row} {n : Nat} {c b : Bool}

theorem Loaded.landing (g : Loaded x n c b) (t : Nat) :
    Ivy.landing (run x) t ↔
      (b=false ∧ t=24616) ∨ (b=true ∧ c=false ∧ t=period*last n+24616) := by
  have e (k : Nat) : slot n c b k=0 ↔ line (program n c) [b] k=[] := by
    rw [←(source n c b k).2,(source n c b k).1.empty]
    rfl
  rw [Literal.Mounted.landing g]
  change (∃k,t=anchor k+164 ∧ slot n c b k≠0 ∧ slot n c b (k+1)=0) ↔ _
  simp only [ne_eq,e,exhausted,anchor,gate]
  unfold span period
  constructor
  · rintro ⟨k,rfl,h,i⟩
    cases b <;> cases c <;> simp at * <;> omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨0,by simp⟩
  exact ⟨last n,by simp⟩

theorem Loaded.same (g : Loaded x n c b) (t : Nat) :
    Ivy.landing (run x) t ↔ Ivy.trip (run x) (span n) t := by
  rw [g.landing,g.trip]

theorem Loaded.fixed (g : Loaded x n c b) :
    (∃t,Ivy.landing (run x) t ∧ ∀u,Ivy.landing (run x) u → u=t) ↔
      Halts CTS.next CTS.halted (CTS.initial (program n c) [b]) := by
  simp only [g.same]
  exact g.uniqueTrip

end Rule30.HiddenTile.Ivy.Gap
