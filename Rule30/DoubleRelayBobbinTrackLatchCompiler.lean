import Rule30.DoubleRelayBobbinTrackLatchSimulation

/-! A permanent terminal orbit from the same table and the same
initialization for both halting and nonhalting configurations.
Every singleton visit certifies a genuine controller halt. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))

include ne hw safe

theorem sustained (p : Halts (Track.step c) (·=[]) w) :
    ∃k,∀i,(machine (strip a c)).state (false,input a c w) (k+2*i)=(false,[false]) :=
  (simulation a c ne).complete safe (represents a c hw) p

theorem unit_iff :
    (∃k,((machine (strip a c)).state (false,input a c w) k).2.length=1) ↔
      Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨k,f⟩
    exact (simulation a c ne).sound safe (represents a c hw) k f
  intro p
  obtain ⟨k,f⟩ := sustained a c ne hw safe p
  exact ⟨k+2*0,by rw [f];rfl⟩

theorem singleton_iff :
    (∃k,(machine (strip a c)).state (false,input a c w) k=(false,[false])) ↔
      Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨k,f⟩
    exact (unit_iff a c ne hw safe).mp ⟨k,by rw [f];rfl⟩
  intro p
  obtain ⟨k,f⟩ := sustained a c ne hw safe p
  exact ⟨_,f 0⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
