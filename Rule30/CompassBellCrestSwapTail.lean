import Rule30.CompassBellCrestSwapHead

/-!
Only the two remaining quotients, height and carry are needed
after a sample. Equality of the first three values fixes all
future commands and the common physical path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile

structure Same (a b : Input) (i : Nat) : Prop where
  height : a.h=b.h
  left : up a i=up b i
  right : down a i=down b i

variable {a b : Input} {i j : Nat}

theorem Same.next (e : Same a b i) : Same a b (i+1) := by
  have l := e.left
  have r := e.right
  unfold up at l
  unfold down at r
  refine ⟨e.height,?_,?_⟩
  · rw [up,up,Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,l]
  rw [down,down,Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,r]

theorem Same.later (e : Same a b i) (l : i≤j) : Same a b j := by
  induction j with
  | zero => rw [show i=0 by omega] at e;exact e
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with k|k
    · exact (ih (by omega)).next
    rw [←k];exact e

theorem Same.command (e : Same a b i) : instruction a i=instruction b i := by
  rw [instruction,instruction,e.left,e.right]

theorem Same.rank (e : Same a b i) : Borrow.rank a i=Borrow.rank b i := by
  rw [Borrow.rank,Borrow.rank,e.height,e.left,e.right]

theorem Same.slots (e : Same a b i) : Borrow.slots a i=Borrow.slots b i := by
  rw [Borrow.slots,Borrow.slots,e.height,e.rank]

theorem Same.visit (e : Same a b i) (l : i<a.h) :
    Borrow.visit a i=Borrow.visit b i := by
  rw [aligns l,aligns (a:=b) (show i<b.h by rw [←e.height];exact l),e.slots]

theorem Same.address (e : Same a b i) (l : i<a.h) :
    spot a i=spot b i := by rw [spot,spot,e.visit l,e.height]

theorem Same.date (e : Same a b i) (l : i<a.h) :
    tick a (Borrow.visit a i)=tick b (Borrow.visit b i) := by
  rw [e.visit l,common e.height]

theorem Same.future (e : Same a b i) (l : i≤j) :
    ∃ v, past a j=past a i++v ∧ past b j=past b i++v := by
  induction j with
  | zero => rw [show i=0 by omega];exact ⟨[],by simp,by simp⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · have q : i≤j := by omega
      obtain ⟨v,r,s⟩ := ih q
      rw [recurrence,recurrence,r,s,List.append_assoc,List.append_assoc,
        (e.later q).command,e.height]
      exact ⟨_,rfl,rfl⟩
    exact ⟨[],by simp,by simp⟩

theorem Same.rest (e : Same a b i) (l : i<a.h) : Swap.rest a i=Swap.rest b i := by
  obtain ⟨v,r,s⟩ := e.future (Nat.le_of_lt l)
  have h := e.height
  have d := (e.later (Nat.le_of_lt l)).command
  rw [h] at s
  rw [h] at d
  rw [Swap.rest,Swap.rest,plan,plan,r,s,List.append_assoc,List.append_assoc,
    Borrow.slots,Borrow.slots,←units a,←units b,Nat.add_assoc,Nat.add_assoc,
    List.drop_append,List.drop_append,e.rank,h,d]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
