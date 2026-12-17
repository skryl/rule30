import Rule30.BobbinLogicPendulumDichotomy

/-! A second cut of the same word, now after 4023. The marker
stays fixed through all synchronized sweeps. One bit of its next
binary appendant tests for a phase change. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)
open Branch (sec)
set_option Elab.async false

def tag : Tape := [4,0,2,3]
def tail (n : Nat) : Tape := 4::rep block n
def splitAt (n : Nat) : Cut := ⟨2,tag,tail n⟩

def state (n : Nat) : State := ⟨3,tail n++tag⟩

def tape (n : Nat) := Energy.literal 2 (tail n)++children tag

def queue (n t : Nat) := line source (tape n) (stamp (tape n) t)

/-- At offset 10 from the right end, with offset zero the last bit.
None explicitly distinguishes a queue too short to sample. -/
def tap (w : Word) : Option Bool := w.reverse[10]?

def sample (n t : Nat) := tap (queue n t)

theorem install (n : Nat) : scan 0 (tape n)=state n := by
  rw [tape,scan.append,Energy.install]
  change pre (tail n) (send 2 tag)=_
  rw [show send 2 tag=⟨3,tag⟩ by decide]
  rfl

theorem size (n : Nat) : (tape n).length=25*n+23 := by
  rw [tape,List.length_append,Energy.size,tail,List.length_cons,Radix.repeatLength]
  change 5*(5*n+1)+2+16=_
  omega

theorem next (n t : Nat) :
    queue n (t+1)=children (turns (state n) t).ones := by
  rw [queue,stamp,produced,Fifo.exact,install]

theorem splitAt.state (n : Nat) : (splitAt n).state=Tap.state n := by
  change (⟨(send 2 tag).write,tail n++(send 2 tag).ones⟩ : State)=_
  rw [show send 2 tag=⟨3,tag⟩ by decide]
  rfl

theorem tag.fixed (t : Nat) : iterate 2 tag t=tag := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate,ih,sec,show send 2 tag=⟨3,tag⟩ by decide]

theorem splitAt.clock (n t : Nat) : (splitAt n).clock t=3 := by
  rw [Cut.clock.eq]
  change (send 2 (iterate 2 tag t)).write=_
  rw [tag.fixed,show send 2 tag=⟨3,tag⟩ by decide]

theorem synced (n t : Nat) :
    Sync n t ↔ Steady (splitAt n).p (splitAt n).whole t := sync n t

theorem write (n t : Nat) (h : Sync n t) :
    (turns (state n) (t+1)).write=3+delta 2 (rep block (n+1)) t := by
  have a := Cut.next (x:=splitAt n) ((synced _ _).mp h)
  rw [splitAt.state,splitAt.clock] at a
  exact a

theorem suffix (n t : Nat) (h : Sync n t) :
    ∃r,(turns (state n) t).ones=r++tag := by
  have a := Cut.actual (x:=splitAt n) ((synced _ _).mp h)
  rw [splitAt.state] at a
  rw [a,Cut.state,Cut.roll.left,Cut.roll.p]
  change ∃r,((splitAt n).roll t).right++sec (iterate 2 tag t) 2=r++tag
  rw [tag.fixed,sec,show send 2 tag=⟨3,tag⟩ by decide]
  exact ⟨_,rfl⟩

theorem tap.append (u v : Word) (l : 10<v.length) : tap (u++v)=tap v := by
  rw [tap,List.reverse_append,List.getElem?_append_left (by rw [List.length_reverse];exact l)]
  rfl

theorem tap.table (p : Digit) :
    10<(children (send p tag).ones).length ∧
    tap (children (send p tag).ones)=some ((send p tag).write==3) := by
  decide +revert +kernel

theorem tap.read (w : Word) : tap (w++children tag)=some true := by
  rw [append _ _ (by decide)]
  decide

theorem first (n : Nat) : sample n 0=some true := tap.read _

theorem following (n t : Nat) (h : Sync n t) : sample n (t+1)=some true := by
  obtain ⟨r,e⟩ := suffix n t h
  rw [sample,next,e,children,List.flatMap_append]
  exact tap.read _

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
