import Rule30.DoubleRelayBobbinCrossTime

/-! The chosen instruction applies to every record in the packed
bank. The other register has already begun its next generation when
the B decisions are made. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def bTime (c : Control) (s : State) := ticks s+4*(mid c s).x
def writes (c : Control) (q : CTS.Config (program c)) (t : Nat) (out : Word) :=
  ∃tail,(iterateSource CTS.next q t).tape=true::tail ∧
    (iterateSource CTS.next q (t+1)).tape=tail++out

theorem xRecords (c : Control) (s : State) (i : Nat) (l : i≤s.x) :
    iterateSource CTS.next (first c s) (8*i)=atPhase c s.p
      ((copies X (s.x-i)++copies Y s.y)++copies A (scale c.x s.p*i)) := by
  have u := Code.passBy (p:=program c) (slot s.p) (copies X i)
    (copies X (s.x-i)++copies Y s.y)
  rw [←List.append_assoc,←join,Nat.add_sub_of_le l,copies.length,
    show X.length=8 from rfl,same,←send,onX] at u
  exact u

theorem bStart (c : Control) (s : State) :
    iterateSource CTS.next (first c s) (bTime c s)=
      atPhase c (turn c s).p (copies B (mid c s).y++copies X (turn c s).x) := by
  rw [bTime,Code.plus,middle]
  have u := Code.passBy (p:=program c) (slot (mid c s).p) (copies A (mid c s).x)
    (copies B (mid c s).y)
  rw [copies.length,show A.length=4 from rfl,move,←send,onA] at u
  exact u

theorem bRecords (c : Control) (s : State) (i : Nat) (l : i≤(mid c s).y) :
    iterateSource CTS.next (first c s) (bTime c s+8*i)=atPhase c (turn c s).p
      ((copies B ((mid c s).y-i)++copies X (turn c s).x)++
        copies Y (scale c.y (turn c s).p*i)) := by
  rw [Code.plus,bStart]
  have u := Code.passBy (p:=program c) (slot (turn c s).p) (copies B i)
    (copies B ((mid c s).y-i)++copies X (turn c s).x)
  rw [←List.append_assoc,←join,Nat.add_sub_of_le l,copies.length,
    show B.length=8 from rfl,same,←send,onB] at u
  exact u

theorem xWrite (c : Control) (s : State) (i : Nat) (l : i<s.x) :
    writes c (first c s) (8*i) (copies A (scale c.x s.p)) := by
  rw [writes,Code.plus,xRecords c s _ (Nat.le_of_lt l),
    show s.x-i=s.x-i-1+1 by omega,copies]
  refine ⟨_,rfl,?_⟩
  have e : (program c).rules (slot s.p)=copies A (scale c.x s.p) := by
    cases s.p <;> rfl
  rw [←e]
  rfl

private theorem fourth (c : Control) (p : Bool) (w : Word) :
    writes c (atPhase c p (B++w)) 3 (copies Y (scale c.y p)) := by
  rw [writes]
  refine ⟨[false,false,false,false]++w,?_,?_⟩ <;> cases p <;> rfl

theorem bWrite (c : Control) (s : State) (i : Nat) (l : i<(mid c s).y) :
    writes c (first c s) (bTime c s+8*i+3) (copies Y (scale c.y (turn c s).p)) := by
  have u := bRecords c s i (Nat.le_of_lt l)
  rw [show (mid c s).y-i=(mid c s).y-i-1+1 by omega,copies,
    List.append_assoc,List.append_assoc] at u
  rw [writes,Nat.add_assoc (bTime c s+8*i) 3 1,Code.plus,Code.plus _ (bTime c s+8*i) (3+1),u]
  exact fourth _ _ _

end Rule30.DoubleRelay.Bobbin.Cross
