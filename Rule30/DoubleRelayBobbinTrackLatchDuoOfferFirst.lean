import Rule30.DoubleRelayBobbinTrackLatchDuoOfferLine
import Rule30.CompassQueueFlareHeartbeat

/-! The first high of the local bit and the first alarm occur on
their actual dates. A quiet run needs no finite schedule bound. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def Decision (x : Row) (k : Nat) := read x k=true ∧ ∀j<k,read x j=false
def Failed (p : Inputs) (n : Nat) := prior p n ∧ go p n=false

variable {x : Row} {p : Inputs} {k n : Nat}

theorem Prepared.decision (g : Prepared x) :
    Decision x k ↔ first x (11*k+29) := by
  have lower (f : ∀j<k,read x j=false) : Clear x k := by
    intro u h e
    obtain ⟨j,v,r⟩ := (Port.time g.opened.ready _).mp e
    have l : j<k := by unfold flightTime at r;omega
    exact Bool.false_ne_true ((f j l).symm.trans v.1.2)
  constructor
  · exact fun e => (g.sensed (lower e.2)).mp e.1
  intro v
  have h (j : Nat) (l : j≤k) : Clear x j := by
    intro u b y
    have := y.unique v
    omega
  refine ⟨(g.sensed (h _ (by omega))).mpr v,fun j l=>?_⟩
  apply Bool.eq_false_iff.mpr
  intro z
  have := ((g.sensed (h j (by omega))).mp z).unique v
  omega

theorem first_failure (a : go p k=false) : ∃i,i≤k ∧ Failed p i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : prior p k
    · exact ⟨k,Nat.le_refl _,z,a⟩
    apply Classical.byContradiction
    intro g
    apply z
    intro j l
    cases e : go p j
    · obtain ⟨i,b,c⟩ := ih j l e
      exact False.elim (g ⟨i,by omega,c⟩)
    rfl

theorem Failed.date (f : Failed p k) : first (line p) (40+286*k) := by
  rw [show 40+286*k=11*index k+29 by unfold index;omega]
  exact (timing (p:=p) (localCell f.1)).2.mpr f.2

theorem halt : rings (line p) ↔ ∃k,Failed p k := by
  refine ⟨?_,fun ⟨_,z⟩ => z.date.rings⟩
  intro e
  obtain ⟨j,g⟩ := earliest ((prep p).opened.ready.armed.detector.mp e)
  have v := (prep p).opened.ready.armed.report g
  apply Classical.byContradiction
  intro b
  have y (k : Nat) : prior p k := by
    intro t _
    cases f : go p t
    · obtain ⟨i,_,q⟩ := first_failure f
      exact False.elim (b ⟨i,q⟩)
    rfl
  exact (timing (p:=p) (localCell (y j))).1 _ (by unfold index flightTime;omega) v

theorem decision : Decision (line p) n ↔ ∃k,Failed p k ∧ n=index k := by
  rw [(prep p).decision]
  constructor
  · intro z
    obtain ⟨k,f⟩ := halt.mp z.rings
    have := z.unique f.date
    exact ⟨k,f,by unfold index;omega⟩
  rintro ⟨k,h,rfl⟩
  rw [show 11*index k+29=40+286*k by unfold index;omega]
  exact h.date

theorem report (t : Nat) : Column.Heartbeat.breaks (line p) t ↔
    ∃k,Failed p k ∧ t=39+286*k := by
  rw [Column.Heartbeat.first_miss (prep p).opened.ready.armed]
  constructor
  · intro z
    obtain ⟨k,f⟩ := halt.mp z.rings
    have := z.unique f.date
    exact ⟨k,f,by omega⟩
  rintro ⟨k,h,rfl⟩
  rw [show 39+286*k+1=40+286*k by omega]
  exact h.date

theorem intact : Column.Heartbeat.intact (line p) ↔ ∀k,go p k=true := by
  rw [Column.Heartbeat.exact_clock (prep p).opened.ready.armed,halt]
  constructor
  · intro e k
    cases h : go p k
    · obtain ⟨j,_,g⟩ := first_failure h
      exact False.elim (e ⟨j,g⟩)
    rfl
  rintro e ⟨k,_,h⟩
  exact Bool.false_ne_true (h.symm.trans (e _))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
