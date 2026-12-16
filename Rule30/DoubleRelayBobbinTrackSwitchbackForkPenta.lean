import Rule30.DoubleRelayBobbinTrackSwitchbackForkSelect
import Rule30.DoubleRelayBobbinTrackPostReaderPulse

/-! Each trial starts on a selected *appended* Penta report. Its high
and low cases choose different physical questions and two different
signature gaps. The selection is external. The later growing sequence
of questions is read from the same orbit but need not be Penta data. -/
namespace Rule30.TrackChime.Switchback.Fork.Trial
open DoubleRelay.Bobbin.Track.Post
open Reader.Jobs (Job payload accepts)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable (a : Job) (n : Nat)

def rank := Reader.Jobs.service.rank ((payload a).length+n)
def receiver := Selected.receiver Reader.Jobs.service.source (payload a) (rank a n)
def board := Selected.board Reader.Jobs.service.source (payload a) (rank a n)
def bit := heads Reader.Jobs.service.source (payload a) (rank a n)
def high (d : Bool) := Heard d (receiver a n) 49403 true
def low (d : Bool) := Heard d (receiver a n) 91190 false

theorem fresh : (payload a).length≤rank a n :=
  Nat.le_trans (Nat.le_add_right _ n) (Reader.Jobs.service.high _)

theorem birth :
    ∃i<rank a n,Dovetail.written Reader.Jobs.service.source (payload a) (rank a n) i (receiver a n 224) ∧
      Reader.tick (board a n) Reader.Jobs.service.source (payload a) i<
        Reader.tick (board a n) Reader.Jobs.service.source (payload a) (rank a n) ∧
      Reader.pin (board a n) Reader.Jobs.service.source (payload a) i<
        Reader.pin (board a n) Reader.Jobs.service.source (payload a) (rank a n) ∧
      Reader.bit (board a n) Reader.Jobs.service.source (payload a) i=true := by
  obtain ⟨i,l,g,_,_,h⟩ := Selected.generated (rank a n) (Reader.Jobs.service.ongoing a) (fresh a n)
  have q := Reader.ordered (board a n) (Reader.Jobs.service.ongoing a) l
  exact ⟨i,l,g,q.1,q.2,h⟩

theorem registered (d : Bool) :
    (high a n d ↔ bit a n=true) ∧ (low a n d ↔ bit a n=false) ∧
    Open id 1 (run (receiver a n) (if bit a n then 124199 else 124177)) (bit a n) :=
  Selected.receive (rank a n) (Reader.Jobs.service.ongoing a) d

theorem chosen :
    pin id 0 (receiver a n) true 0=(if bit a n then 224 else 202) := by
  have u : receiver a n 224=bit a n :=
    (Selected.captured (rank a n) (Reader.Jobs.service.ongoing a)).1
  rw [Fork.pin,value,show site true=224 by rfl,u,site]

theorem terminates (d : Bool) :
    (∃j,high a j d) ↔ accepts a := by
  constructor
  · rintro ⟨j,q⟩
    exact (Reader.Jobs.reports a).mp ⟨(payload a).length+j,((registered a j d).1).mp q⟩
  intro g
  obtain ⟨k,v⟩ := Reader.Jobs.permanent a g
  exact ⟨k,((registered a k d).1).mpr (v _ (Nat.le_add_left k _))⟩

theorem cofinal (d : Bool) (k : Nat) :
    (∃j,k≤j ∧ high a j d) ↔ accepts a := by
  constructor
  · rintro ⟨j,_,h⟩
    exact (terminates a d).mp ⟨j,h⟩
  intro g
  obtain ⟨j,v⟩ := Reader.Jobs.permanent a g
  refine ⟨k+j,Nat.le_add_right ..,((registered a _ d).1).mpr ?_⟩
  apply v
  omega

end Rule30.TrackChime.Switchback.Fork.Trial
