import Rule30.DoubleRelayBobbinShiftDecisions

/-! One-bit reuse. The copy written on the marker's fourth command
becomes a real conditional X append on its next visit. Flipping that
one generated head bit changes x immediately and y one pass later.
The discrepancy can be read from y arbitrarily many passes later. -/
namespace Rule30.DoubleRelay.Bobbin.Shift.Feedback
open HiddenTile.Ivy.Fifo (Word)
open Code (plus)
set_option Elab.async false

def readAt (s : State) (k : Nat) := arrive s k+1
def writeAt (s : State) (k : Nat) := arrive s k+3
def afterFlag (s : State) := 7+8*s.y
def flag (s : State) := CTS.next (mark s)
def toggle (s : State) : State := {s with pc := !s.pc}

def Write (v : CTS.Config table) (t : Nat) (b : Bool) (w : Word) :=
  ∃u,(iterateSource CTS.next v t).tape=b::u ∧
    (iterateSource CTS.next v (t+1)).tape=u++(if b then w else [])

theorem head (s : State) (k : Nat) :
    iterateSource CTS.next (init s) (readAt s k)=flag (runState s k) := by
  rw [readAt,plus,ready];rfl

theorem read (s : State) (k : Nat) :
    Write (init s) (readAt s k) (runState s k).pc X := by
  rw [Write,plus,head]
  generalize runState s k=v
  rw [flag,mark]
  cases phase v <;> cases h : v.pc <;>
    simp only [tail,h,Bool.false_eq_true,ite_false,List.append_nil] <;> exact ⟨_,rfl,rfl⟩

private theorem fourth (s : State) : Write (mark s) 3 true (release (phase s)) := by
  rw [Write,mark,tail,token]
  cases phase s <;> cases s.pc <;> exact ⟨_,rfl,rfl⟩

theorem generated (s : State) (k : Nat) :
    Write (init s) (writeAt s k) true (release (bit s k)) := by
  rw [Write,writeAt,Nat.add_assoc,plus,plus _ (arrive s k) (3+1),ready]
  exact fourth _

theorem returned (s : State) (k : Nat) :
    Write (init s) (readAt s (k+1)) (bit s k) X := read s (k+1)

theorem ordered (s : State) (k : Nat) :
    readAt s k<writeAt s k ∧ writeAt s k<readAt s (k+1) := by
  unfold readAt writeAt arrive
  have a := advance control s k
  unfold visit at *
  omega

theorem single (s : State) :
    (flag s).phase=(flag (toggle s)).phase ∧
      ∃v,(flag s).tape=s.pc::v ∧ (flag (toggle s)).tape=(!s.pc)::v := by
  exact ⟨rfl,_,rfl,rfl⟩

theorem finishFlag (s : State) :
    iterateSource CTS.next (flag s) (afterFlag s)=init (act s) := by
  have a := Code.cycle (init s)
  rw [transition,show (init s).tape.length=headTime s+1+afterFlag s by
    change (tape s).length=_
    rw [length,ticks,headTime,afterFlag]
    omega,plus,plus _ (headTime s),contact] at a
  exact a

theorem suffix (s : State) (k : Nat) :
    iterateSource CTS.next (flag s) (afterFlag s+time (act s) k)=
      init (runState (act s) k) := by
  rw [plus,finishFlag,stage]

theorem changesX (s : State) :
    (act (toggle s)).y=(act s).y ∧
    (act (toggle s)).x≠(act s).x ∧ bit (toggle s) 1≠bit s 1 := by
  rw [bit,bit,show runState (toggle s) 1=act (toggle s) by rfl,
    show runState s 1=act s by rfl,operation,operation]
  cases h : s.pc <;> simp [toggle,h,low] <;> omega

theorem changesY (s : State) (j : Nat) :
    (runState (toggle s) (2+j)).y.testBit j≠(runState s (2+j)).y.testBit j := by
  rw [show 2=1+1 by rfl,saved,saved]
  exact (changesX s).2.2

theorem intervention (s : State) (k j : Nat) :
    let z := runState s (k+1)
    let t := readAt s (k+1)
    let d := toggle z
    (iterateSource CTS.next (init s) t).phase=(flag d).phase ∧
    (∃v,(iterateSource CTS.next (init s) t).tape=bit s k::v ∧
       (flag d).tape=(!bit s k)::v) ∧
    iterateSource CTS.next (flag d) (afterFlag z+time (act d) (1+j))=
      init (runState d (2+j)) ∧
    (runState d (2+j)).y.testBit j≠(runState z (2+j)).y.testBit j := by
  dsimp only
  rw [head]
  refine ⟨(single _).1,(single _).2,?_,changesY _ _⟩
  generalize runState s (k+1)=z
  have a : runState (toggle z) (2+j)=runState (act (toggle z)) (1+j) := by
    rw [show 2+j=1+(1+j) by omega,runState,shiftState]
    rfl
  rw [a]
  exact suffix _ _

end Rule30.DoubleRelay.Bobbin.Shift.Feedback
