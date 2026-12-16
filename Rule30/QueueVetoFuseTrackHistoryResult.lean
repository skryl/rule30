import Rule30.QueueVetoFuseTrackHistorySignal

/-! The receiver looks at the same three temporal bits of site
zero on every tick, including the whole pre-contact interval. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace History
open Queue.Flare (bit)

open Phase (heard Contact epoch point)

variable {P w : Word} {c : Clock} {j n k : Nat}

theorem release (h : Contact P w c j n k) (b : Watch c.x)
    (l : (atRank P w j).tape.headD true=true) :
    ∃ m,0<m ∧ Phase.listen (point c j n k) m=0 ∧
      FuseLine.First c.x 0 (epoch c j n k+Phase.wait m) ∧
      FuseLine.live (run c.x (epoch c j n k+Phase.wait m)) 0 := by
  obtain ⟨e,u,d⟩ := h.prepared
  obtain ⟨m,r,z⟩ := Phase.station h.background h.western h.beyond
  obtain ⟨g,y⟩ := Phase.guard u h.ageAt d h.aligned h.western
  exact ⟨m,r,z,first b g (y.trans l) r z⟩

theorem signal (h : Contact P w c j n k) (b : Watch c.x) :
    heard c.x 0 ↔ (atRank P w j).tape.headD true=true := by
  obtain ⟨e,u,d⟩ := h.prepared
  rw [fromStart b h.western h.beyond]
  exact Phase.signal u h.ageAt d h.aligned h.western h.background h.beyond

theorem warning (h : Contact P w c j n k) (b : Watch c.x)
    (l : (atRank P w j).tape.length=10) :
    heard c.x 0 ↔ (atRank P w j).tape=Track.Timing.ten := by
  rw [fromStart b h.western h.beyond,h.warning l]

theorem ends (h : Contact P w c j n k) (b : Watch c.x)
    (l : (atRank P w j).tape.length=10)
    (f : Track.Approaches P w) (v : 0<P.length) :
    heard c.x 0 ↔ Track.Ends (Track.boundary P w) (j+30) ∨
      Track.Ends (Track.boundary P w) (j+10) := by
  rw [fromStart b h.western h.beyond,h.ends l f v]

theorem consistent {j' n' k' : Nat} (b : Watch c.x)
    (u : Contact P w c j n k) (v : Contact P w c j' n' k') :
    (atRank P w j).tape.headD true=(atRank P w j').tape.headD true := by
  have z := (signal u b).symm.trans (signal v b)
  cases d : (atRank P w j).tape.headD true <;>
    cases e : (atRank P w j').tape.headD true <;> simp_all only [Bool.false_eq_true,
      iff_false,iff_true,not_true_eq_false]

end History
end Rule30.QueueVeto.FuseTrack
