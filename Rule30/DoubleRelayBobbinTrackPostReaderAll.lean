import Rule30.DoubleRelayBobbinTrackPostReaderPulse
import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! All programs use the exact same western half-row. Each receives arbitrarily late raw trials at site 164. Their ordinary ticks are indexed by an external job-specific progression. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Jobs

abbrev row (a : Job) := service.row a
def trial (a : Job) (k : Nat) := key k (pack a)
def time (a : Job) (k : Nat) := (service.stamp (trial a k)).receipt
def observed (a : Job) (k : Nat) := run (row a) (time a k) 164

theorem shared (a b : Job) (j : Int) (l : j<38) : row a j=row b j :=
  (service.common a j l).trans (service.common b j l).symm

theorem literal (a : Job) (j : Int) (l : 38≤j) :
    row a j=Reader.literal Penta.Pulse.source (payload a) (j-38) :=
  service.header a j l

theorem blank (a : Job) (j : Int)
    (l : ↑(TrackOrigin.tag Penta.Pulse.source (payload a)).length+39<j) :
    row a j=false := by
  rw [row,service.header a _ (by omega)]
  exact Reader.blank Penta.Pulse.source (payload a) 38 j (by omega)

theorem different (a : Job) (b : Int) {p : Nat} (h : 0<p) :
    ∃j<b,row a j≠row a (j-↑p) := by
  obtain ⟨j,l,c⟩ := service.aperiodic (min b 38) h
  exact ⟨j,by omega,by unfold row;rw [service.common a _ (by omega),service.common a _ (by omega)];exact c⟩

theorem assigned (a : Job) (k : Nat) : service.visit (trial a k)=a := occurs a k

theorem beyond (a : Job) (k : Nat) : k<trial a k := by
  have := size k (pack a)
  unfold trial;omega

theorem raw (a : Job) (k : Nat) :
    observed a k=heads Penta.Pulse.source (payload a)
      (Penta.Pulse.tick (service.index (trial a k))) := service.read a (assigned a k)

theorem effect (a : Job) (k : Nat) :
    let d := service.stamp (trial a k)
    run (d.edit (row a) d.site) (64360*d.hops) 164=(!observed a k) :=
  service.toggle a (assigned a k)

theorem later (a : Job) (k : Nat) : k<time a k :=
  Nat.lt_trans (beyond a k) (service.ordered _).1

theorem rising (a : Job) (k : Nat) : time a k<time a (k+1) := by
  have g : trial a k<trial a (k+1) := by
    have := beyond a k
    rw [trial,trial,key]
    unfold trial at this;omega
  have mono {i j : Nat} (s : i<j) :
      (service.stamp i).receipt<(service.stamp j).receipt := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (show i≤j by omega) with h|rfl
      · exact Nat.lt_trans (ih h) (service.ordered _).2
      exact (service.ordered _).2
  exact mono g

theorem sound (a : Job) (k : Nat) (v : observed a k=true) : accepts a :=
  (reports a).mp ⟨_,(raw a k).symm.trans v⟩

theorem quiet (a : Job) (h : ¬accepts a) (k : Nat) : observed a k=false := by
  cases v : observed a k with
  | false => rfl
  | true => exact False.elim (h (sound a k v))

theorem eventual (a : Job) (h : accepts a) : ∃k,∀r,k≤r → observed a r=true := by
  obtain ⟨k,l⟩ := permanent a h
  refine ⟨k,fun r b => (raw a r).trans (l _ ?_)⟩
  exact Nat.le_trans b (Nat.le_trans (Nat.le_of_lt (beyond a r)) (service.bounds _).1)

theorem detects (a : Job) (p : Nat → Prop) (u : ∀k,∃r,k≤r ∧ p r) (cut : Nat) :
    (∃r,p r ∧ cut≤time a r ∧ observed a r=true) ↔ accepts a := by
  constructor
  · rintro ⟨r,_,_,v⟩
    exact sound a r v
  intro h
  obtain ⟨k,w⟩ := eventual a h
  obtain ⟨r,l,z⟩ := u (k+cut)
  have := later a r
  exact ⟨r,z,by omega,w r (by omega)⟩

end Jobs

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
