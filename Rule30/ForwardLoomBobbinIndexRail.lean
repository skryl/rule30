import Rule30.ForwardLoomBobbinIndexCard

/-! The lookup also fires at two earlier stages. Each bit and its complement occupy consecutive records. In each stage exactly one of those two slots writes the distinguished word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def digit (s : Nat) : Digit := if s=0 then 2 else if s=1 then 0 else 4

def epoch (n h m s : Nat) := clock n h m+s*width n h m

theorem reach (u : Word) (m s : Nat) (l : s<3) :
    line source (raised u) (epoch u.length (u.count true) m s)=band u m (digit s) := by
  rw [epoch,←aligned]
  rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl
  · rw [Nat.zero_mul,Nat.add_zero];exact first _ _
  · rw [Nat.one_mul,←next];exact second _ _
  rw [←thirdDate];exact third _ _

def output (s : Nat) (b : Bool) := if b then Twin.record s else Y

theorem railPair (m s : Nat) (b : Bool) :
    ∃r,band (card m b) (m+2) (digit s)=
      copies Y (m+2)++(output s b++(output s (!b)++r)) := by
  have p := Twin.cases_written (m+2) (digit s) [b]
  rw [show Twin.pairs [b]=Twin.pair b by simp [Twin.pairs],
    Twin.tape,List.flatMap_cons,List.flatMap_nil,List.append_nil,Twin.chunk] at p
  rw [card,join,band,p]
  have q : birth (digit s)=Twin.record s := by
    unfold digit Twin.record;split
    · rfl
    split <;> rfl
  rw [q]
  cases b <;> simp only [output,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    if_false,if_true,List.append_assoc] <;> exact ⟨_,rfl⟩

theorem literal (w tail : Word) (k s : Nat) (b : Bool) (l : s<3) (z : k%5=4)
    (h : line source w k=output s b++tail) :
    Twin.feeds w (k+Twin.offsetAt s) b (Twin.appendAt s) := by
  have o : Twin.offsetAt s<(output s b).length := by
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide
  obtain ⟨a,f⟩ := offset _ _ _ _ _ h o
  have p : (output s b)[Twin.offsetAt s]?.getD false=b := by
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> cases b <;> rfl
  rw [p] at f
  have ht : ∃t,line source w (k+Twin.offsetAt s)=b::t := by
    cases e : line source w (k+Twin.offsetAt s) with
    | nil => contradiction
    | cons x xs => rw [e] at f;exact ⟨xs,by rw [←f];rfl⟩
  have c : table source (k+Twin.offsetAt s)=Twin.appendAt s := by
    change [P,Y,X,[false],Z][(k+Twin.offsetAt s)%5]! = _
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl
    · rw [show (k+Twin.offsetAt 0)%5=0 by unfold Twin.offsetAt;simp;omega];rfl
    · rw [show (k+Twin.offsetAt 1)%5=4 by unfold Twin.offsetAt;simp;omega];rfl
    rw [show (k+Twin.offsetAt 2)%5=2 by unfold Twin.offsetAt;simp;omega];rfl
  obtain ⟨t,e⟩ := ht
  obtain ⟨d,u,g,r,y⟩ := Return.writtenBy e
  rw [c] at y
  exact ⟨d,u,t,g,r,e,y⟩

def codes (w : Word) (k s : Nat) (b : Bool) :=
  Twin.feeds w k b (Twin.appendAt s) ∧ Twin.feeds w (k+5) (!b) (Twin.appendAt s)

theorem rails (w tail : Word) (k s : Nat) (b : Bool) (l : s<3) (z : k%5=4)
    (h : line source w k=output s b++(output s (!b)++tail)) :
    codes w (k+Twin.offsetAt s) s b := by
  refine ⟨literal _ _ _ _ _ l z h,?_⟩
  have h2 := sweep h
  have len : (output s b).length=5 := by
    cases b
    · rfl
    exact Twin.length s
  rw [len,List.append_assoc] at h2
  rw [show k+Twin.offsetAt s+5=k+5+Twin.offsetAt s by omega]
  exact literal _ _ _ _ _ l (by omega) h2

end Rule30.ForwardLoom.Bobbin.Fifo.Index
