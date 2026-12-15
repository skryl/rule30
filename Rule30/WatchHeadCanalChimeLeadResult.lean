import Rule30.WatchHeadCanalChimeLeadTrial
import Rule30.WatchHeadCanalChimeLeadCode

/-! An unbounded raw prefix with oscillator phase qualification.
The installer prepares a strip for the end of one write window.
The six fast taps are a redundant physical display. They are
distinct from the slow clock's high-order tape taps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Watched.Control.Seven.Edge
open Sound

variable (xs : List Letter) (a : Bool)

theorem result :
    let y := code.row (input xs a)
    (Failed y ↔ marked xs a) ∧ (alarmBit.eventually y ↔ marked xs a) ∧
    (Rings y ↔ ¬marked xs a) ∧
    (marked xs a ↔ Binary.Report (slow xs a) shape 0 (count xs) 0) := by
  rw [place]
  refine ⟨(reports xs a).1,(reports xs a).2,?_,(tagEvent xs a).trans (launch xs a).2.symm⟩
  constructor
  · exact fun h p => h.safe.2 ((reports xs a).1.mpr p)
  intro h
  rw [tagEvent] at h
  rw [Bool.eq_false_iff.mpr h]
  exact ringing xs

theorem diagnostic (w : Input) :
    let t := visible xs true (count xs+1)
    (∀i<t,history xs w i=run (physical xs true) i) ∧
    view xs true t (history xs w t)=w ∧
    ((∃i,alarmBit.fires (history xs w i)) ↔ w=key) ∧
    ((∃i,history xs w (i+13) 0≠history xs w i 0) ↔ w=key) :=
  ⟨shared xs w,(replaced xs w).1,decision xs w⟩

theorem enabled :
    let k := count xs
    (∀i<k,¬Binary.Report (slow xs a) shape 0 i 0) ∧
    (∀i≤k,face (run (physical xs a) (visible xs a i))=key ↔ i=k) ∧
    (∀i≤k,seen xs a i≠key) ∧
    visible xs a k=2048*rank xs ∧
    (Binary.Report (slow xs a) shape 0 k 0 ↔ a=true) := by
  refine ⟨(launch xs a).1,phaseWindow xs a,?_,writerTime xs a,(launch xs a).2⟩
  intro i h
  rw [(screen xs a i).2.2]
  exact (clear xs a i h).2

theorem activeWrite :
    let k := count xs
    let q := slow xs true
    (∀d,Binary.Move q shape (q.row (rank xs)) d ↔ d=85*2^k) ∧
    (∀i v,Binary.parse q 4 (q.row (completed xs)) i v=true ↔ k+1=i ∧ v=flag) ∧
    seen xs true (k+1)=key ∧
    visible xs true (k+1)=2048*completed xs+1066 ∧
    visible xs true (k+1)<Port.test (attempts xs) ∧
    Port.Clear (physical xs true) (attempts xs) ∧
    Port.sample (physical xs true) (attempts xs)=false ∧
    Break (physical xs true) (alarmDate xs) := by
  refine ⟨(write xs).1,(write xs).2,(exclusive xs).2,?_,?_,
    (trigger xs).1,(trigger xs).2,broken xs⟩
  · rw [displayTime,stage]
  rw [displayTime,Port.test,attempts];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
