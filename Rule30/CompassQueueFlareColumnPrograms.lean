import Rule30.CompassQueueFlareColumnTime
import Rule30.CompassQueueFlarePanelRange
import Rule30.CompassQueueFlareGroveResult

/-! Applications to all inputs of Panel, the specialized Cut compiler and
the unbounded-depth Grove family. The observer samples at every tick.
Neither the phase nor the instruction number is supplied. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Pulse (Word)
open Bell.Crest.Scan.Relay (Form FirstMark)
open Flare.Relay (program target atStep)

variable {w : Word} {t d k : Nat}

theorem armed (w : Word) : Armed (Bell.Crest.Scan.Panel.code.row w) (site 0) := by
  rw [Bell.Crest.Scan.Panel.encoded];exact Bell.Crest.Scan.Panel.ready _

theorem panel (w : Word) : detects (Bell.Crest.Scan.Panel.code.row w) ↔
    Halts CTS.next target.marked (CTS.initial program w) := by
  rw [equivalence (armed _)]
  rcases Bell.Crest.Scan.Ribbon.all w with ⟨safe,clean⟩|⟨i,m,_⟩
  · rw [Bell.Crest.Scan.Panel.encoded]
    exact iff_of_false (Bell.Crest.Scan.Panel.silent clean) (fun ⟨i,e⟩ => safe i e)
  exact iff_of_true (Bell.Crest.Scan.Panel.hit m).2.1.rings ⟨_,m.2⟩

theorem date (w : Word) (t : Nat) : initialPair (Bell.Crest.Scan.Panel.code.row w) t ↔
    ∃ k,FirstMark w (3*k+1) ∧ t+1=39+286*k := by
  rw [time (armed _)]
  constructor
  · intro h
    rcases Bell.Crest.Scan.Ribbon.all w with ⟨_,clean⟩|⟨k,m,_⟩
    · rw [Bell.Crest.Scan.Panel.encoded] at h
      exact False.elim (Bell.Crest.Scan.Panel.silent clean h.rings)
    have u := h.unique (Bell.Crest.Scan.Panel.hit m).2.1
    exact ⟨k,m,by unfold Bell.Crest.Scan.Panel.tickAt at u;omega⟩
  rintro ⟨k,m,e⟩
  rw [show t+2=Bell.Crest.Scan.Panel.tickAt k+16 by unfold Bell.Crest.Scan.Panel.tickAt;omega]
  exact (Bell.Crest.Scan.Panel.hit m).2.1

theorem cut (f : Form w) : detects (Cut.Double.install.row w) ↔
    Halts CTS.next target.marked (CTS.initial program w) := by
  rw [equivalence (Cut.Double.armed _),← Cut.Double.intrinsic f]
  exact exists_congr (fun _ => (Bell.Crest.Scan.Relay.literal _).symm)

theorem grove (h : w.length=2^d) : detects (Grove.code.row (Grove.input d w)) ↔
    Halts CTS.next Grove.target.marked (Grove.home (Grove.input d w)) := by
  rw [← Grove.intrinsic h,Grove.installed h]
  exact (cut (Grove.form d w)).trans (Cut.Double.allTicks (Grove.form d w)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
