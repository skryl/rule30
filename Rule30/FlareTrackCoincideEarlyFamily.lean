import Rule30.FlareTrackCoincideEarlyLink
import Rule30.DoubleRelayBobbinTrackNineteenFamily

/-! All future deliveries in an unbounded family. The receiver is unchanged when the width or arbitrary filler changes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {w : Word} {r : Nat} {a b : Bool}

namespace Early
open Nineteen (P input start date)
open Coincide.Early (install)

theorem equalSamples (l : Nineteen.Layout w r a b) (i : Nat) : raw P w i=raw P (input a b) i := by
  have m : ∀d,sourceBit P w (Stride.date P w i+d)=sourceBit P (input a b) (Stride.date P (input a b) i+d) := by
    intro d
    apply Bool.eq_iff_iff.mpr
    rw [bitHigh,bitHigh,Nineteen.request]
    exact Nineteen.same l _ _
  have f := m 0
  rw [Nat.add_zero,Nat.add_zero] at f
  simp only [raw,m 10,m 20,f]

theorem carried (m : Nat) (l : Nineteen.Layout w r a b) : relay (install m a b) m P w := by
  obtain ⟨g,h,d⟩ := grounded m a b
  exact ⟨g,h,fun i o => (d i o).trans (equalSamples l i).symm⟩

theorem family (m : Nat) (l : Nineteen.Layout w r a b) :
    relay (install m a b) m P w ∧
    (Column.detects (install m a b) ↔ Halts CTS.next CTS.halted (boundary P w)) ∧
    (Column.Heartbeat.intact (install m a b) ↔ ¬Halts CTS.next CTS.halted (boundary P w)) := by
  refine ⟨carried m l,?_,?_⟩
  · rw [exact,Nineteen.halts,Nineteen.decision l]
  rw [intact,Nineteen.decision l]
  cases a <;> cases b <;> decide

theorem sample (m : Nat) (l : Nineteen.Layout w r a b) (h : a || b) (i : Nat) :
    (run (install m a b) (45+11*i) (siteAt m+6)=true ↔
      High (boundary P w) (Stride.date P w i)) ∧
    (High (boundary P w) (Stride.date P w i) ↔ a=false ∧ i=4) := by
  have f := (contacts (carried m l) (Coincide.Early.available _ _ _ h (4+i))).2.1
  have u : run (install m a b) (45+11*i) (siteAt m+6)=true ↔
      High (boundary P w) (Stride.date P w i) := by
    rw [show 45+11*i=11*(4+i)+1 by omega,run_add]
    exact f
  exact ⟨u,u.symm.trans (isolated m a b h i)⟩

end Early

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
