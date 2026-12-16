import Rule30.QueueVetoFuseTrackPhaseStation

/-! Conditional receiver for the compiled eight phases. No guard,
tap value or receiver position needs to be prescribed separately.
It remains to produce the western promise at a genuine echo and
exclude reports before the guaranteed interval. -/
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
namespace Phase
open Queue.Flare (bit)


structure Contact (P w : Word) (c : Clock) (j n k : Nat) : Prop where
  prepared : ∃ e : Encoding,c.x=e.row w ∧ Deep c j (e.start w)
  background : Starts c.x
  loaded : Queue.Binary.Loaded c (table P)
  age0 : c.E=age 0 (Weave.input w)
  route : Route P c j n
  aligned : Aligned c j n k
  western : Base (run c.x (epoch c j n k)) (point c j n k) 124
  beyond : 19≤point c j n k

variable {P w : Word} {c : Clock} {j n k : Nat}

theorem Contact.ageAt (h : Contact P w c j n k) :
    c.E+n=age j (atRank P w j).tape := by
  obtain ⟨l,rfl⟩ := (TrackSignal.route h.loaded h.age0 j n).mp h.route
  exact (Queue.Binary.reaches h.age0 l).2.1

theorem Contact.warning (h : Contact P w c j n k)
    (l : (atRank P w j).tape.length=10) :
    heard (run c.x (epoch c j n k)) 0 ↔ (atRank P w j).tape=Track.Timing.ten := by
  obtain ⟨e,u,b⟩ := h.prepared
  rw [signal u h.ageAt b h.aligned h.western h.background h.beyond]
  have v : (atRank P w j).tape.headD true=true ↔ (atRank P w j).tape.head?=some true := by
    generalize (atRank P w j).tape=tape at l ⊢
    cases tape with
    | nil => contradiction
    | cons z tape => simp
  rw [v]
  exact (show _ ↔ (atRank P w j).tape.length=10 ∧ (atRank P w j).tape.head?=some true
    from ⟨fun r => ⟨l,r⟩,And.right⟩).trans (Beacon.unique P w j)

theorem Contact.ends (h : Contact P w c j n k)
    (l : (atRank P w j).tape.length=10)
    (f : Track.Approaches P w) (b : 0<P.length) :
    heard (run c.x (epoch c j n k)) 0 ↔
      Track.Ends (Track.boundary P w) (j+30) ∨
      Track.Ends (Track.boundary P w) (j+10) := by
  rw [h.warning l,←Beacon.two f b,Beacon.observed]
  exact ⟨fun t => ⟨((TrackSignal.route h.loaded h.age0 j n).mp h.route).1,t⟩,And.right⟩

open Queue.Flare

theorem Contact.veto (h : Contact P w c j n k)
    (l : (atRank P w j).tape.headD true=true) :
    ¬heard (Copy.flip (run c.x (epoch c j n k)) (point c j n k)) 0 := by
  obtain ⟨e,u,b⟩ := h.prepared
  obtain ⟨g,y⟩ := guard u h.ageAt b h.aligned h.western
  obtain ⟨m,_,z⟩ := station h.background h.western h.beyond
  have r : Face (Copy.flip (run c.x (epoch c j n k)) (point c j n k)) (point c j n k) := by
    constructor
    · intro i v
      rw [Copy.flip,if_neg (by omega)];exact g.1 _ v
    intro i v d
    rw [Copy.flip,if_neg (by omega)];exact g.2 _ v d
  rintro ⟨t,d⟩
  rw [←z] at d
  exact quiet r (by rw [Copy.flip,if_pos rfl,y,l];rfl) m t d

end Phase
end Rule30.QueueVeto.FuseTrack
