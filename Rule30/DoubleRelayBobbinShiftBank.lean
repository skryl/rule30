import Rule30.DoubleRelayBobbinShiftReuse

/-! A second read of the same generated decision. After the marker
and exactly twice the previous bank size there is an extra Y iff the
marker wrote one. Its third site is a conditional YY write. If there
is no extra Y then the third site of the next pass is low. -/
namespace Rule30.DoubleRelay.Bobbin.Shift.Feedback
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
open Code (shift plus passBy)
set_option Elab.async false

def bankAt (s : State) (k : Nat) :=
  arrive s (k+1)+8+16*(runState s k).y+2

theorem count (s : State) (k : Nat) :
    (runState s (k+1)).y=2*(runState s k).y+(bit s k).toNat := by
  rw [next,operation,bit,low_eq]

theorem elapsed (s : State) (k : Nat) :
    time s (k+2)=arrive s (k+1)+(8+8*(runState s (k+1)).y) := advance _ _ _

private theorem yAt (s : State) (m : Nat) (h : s.y=m+1) :
    Write (init s) (headTime s+8+8*m+2) true (copies Y 2) := by
  let a := copies X (prefixCount s)++token s.pc++copies Y m
  have d : tape s=a++Y := by
    rw [tape,tail,h,copies.back]
    simp only [a,List.append_assoc]
  have l : a.length=headTime s+8+8*m := by
    unfold a
    rw [List.length_append,List.length_append,copies.length,copies.length]
    rfl
  have w := passBy (p:=table) (slot s.pad) a Y
  rw [←d,l,←Code.add,←Code.add,headTime,advanceX,
    show shift (p:=table) (slot (phase s)) 8=slot (phase s) by exact same _ 1,same] at w
  have u (p : Bool) (v : Word) : Write (cfg p (Y++v)) 2 true (copies Y 2) := by
    cases p <;> exact ⟨_,rfl,rfl⟩
  rw [Write,Nat.add_assoc (headTime s+8+8*m) 2 1,plus,plus _ (headTime s+8+8*m)]
  change iterateSource CTS.next (init s) (headTime s+8+8*m)=cfg (phase s) _ at w
  rw [w]
  exact u _ _

private theorem noY (s : State) :
    Write (init s) 2 false (copies Y 2) := by
  rw [Write,init,tape,tail,if_neg (by decide : ¬false=true)]
  cases prefixCount s <;> cases s.pad <;> cases s.pc
  all_goals refine ⟨_,rfl,?_⟩
  all_goals rw [List.append_nil];rfl

theorem bank (s : State) (k : Nat) :
    Write (init s) (bankAt s k) (bit s k) (copies Y 2) := by
  have d := count s k
  cases h : bit s k <;> rw [h] at d
  · have e : bankAt s k=time s (k+2)+2 := by
      rw [elapsed,bankAt,d];simp;omega
    rw [e,Write,Nat.add_assoc (time s (k+2)) 2 1,plus,plus _ (time s (k+2)),stage]
    exact noY _
  have e : bankAt s k=time s (k+1)+(headTime (runState s (k+1))+8+8*(2*(runState s k).y)+2) := by
    change time s (k+1)+headTime (runState s (k+1))+8+16*(runState s k).y+2=_
    omega
  rw [e,Write,Nat.add_assoc (time s (k+1)) _ 1,plus,plus _ (time s (k+1)),stage]
  exact yAt _ _ d

theorem separation (s : State) (k : Nat) :
    bankAt s k=readAt s (k+1)+9+16*(runState s k).y := by
  unfold bankAt readAt;omega

theorem beforeNext (s : State) (k : Nat) (h : 0<s.x) :
    bankAt s k<readAt s (k+2) := by
  have u := more s h (k+2)
  have e : readAt s (k+2)=time s (k+2)+4*prefixCount (runState s (k+2))+1 := rfl
  rw [e,elapsed,count,bankAt,prefixCount]
  omega

end Rule30.DoubleRelay.Bobbin.Shift.Feedback
