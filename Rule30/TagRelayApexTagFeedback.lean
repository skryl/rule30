import Rule30.TagRelayApexTagRead

/-! A literal read at the head, the three newly occupied slots following
the surviving prefix, and subsequent head reads at one fixed column.
The four recurrent writes put the same triple at four different offsets. -/
namespace Rule30.TagRelay.Apex.Tag
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Ivy.Fifo (Word line takeOne)

namespace Screen
variable {x : Row} {i : Nibble} {n k : Nat}

theorem limit (i : Nibble) (n : Nat) : (reaches i n).length≤7 := by
  rw [←(correct i n).2]
  exact (show ∀j : Nibble,(tape j).length≤7 by decide +kernel) _

private theorem succession (i : Nibble) (n : Nat) :
    reaches i (n+1)=takeOne (Ivy.Fifo.table source n) (reaches i n) :=
  Ivy.Fifo.tick _ _ _

/-- In any visit (also across intervening writes), an occupied slot
arrives at the head after exactly its zero-based slot index in visits. -/
theorem later (g : Prepared x i) (l : k<(reaches i n).length) :
    run x (visit*(n+k)+1267) (-619)=(reaches i n)[k]?.getD false := by
  rw [head g]
  induction k generalizing n with
  | zero => simp [List.head?_eq_getElem?]
  | succ k ih =>
    rw [show n+k.succ=n+1+k by omega]
    have b : k<(reaches i (n+1)).length ∧
        (reaches i (n+1))[k]?=(reaches i n)[k+1]? := by
      rw [succession]
      cases w : reaches i n with
      | nil => simp [w] at l
      | cons d u =>
        have h : k<u.length := by rw [w,List.length_cons] at l;omega
        cases d <;> simp [takeOne,h,List.getElem?_append_left]
        omega
    rw [ih b.1,b.2]

/-- The read bit of the current visit selects all or none of the
nonempty appendant. This equation also covers empty input. -/
theorem decision (g : Prepared x i) (p : n%3=2) :
    reaches i (n+1)=(reaches i n).tail ++
      (if run x (visit*n+1267) (-619) then bits "011" else []) := by
  rw [head g,succession]
  have c : Ivy.Fifo.table source n=bits "011" := by
    change (if n%3=2 then bits "011" else [])=_
    rw [if_pos p]
  rw [c]
  cases reaches i n with
  | nil => rfl
  | cons d u => cases d <;> simp [takeOne]

/-- Each admitted digit is visible on the very next visit, and is
read again on the head column after the older bits have passed. -/
theorem feedback (g : Prepared x i) (p : n%3=2)
    (f : run x (visit*n+1267) (-619)=true) (j : Fin 3) :
    ∃r : Fin 7, r.val=(reaches i n).tail.length+j.val ∧
      run x (visit*(n+1)+time true r) (site true r)=true ∧
      decode false r (run x (visit*(n+1)+time false r) (site false r))=
        decide (j.val≠0) ∧
      run x (visit*(n+1+r.val)+1267) (-619)=decide (j.val≠0) := by
  have a := decision g p
  rw [f,if_pos rfl] at a
  have h : (reaches i n).tail.length+j.val<(reaches i (n+1)).length := by
    rw [a,List.length_append,show (bits "011").length=3 from rfl];omega
  let r : Fin 7 := ⟨_,Nat.lt_of_lt_of_le h (limit i (n+1))⟩
  refine ⟨r,rfl,?_,?_,?_⟩
  · rw [occupied g]
    exact decide_eq_true h
  · rw [data g,a,List.getElem?_append_right (by change _≤_+j.val;omega)]
    change ((bits "011")[_+j.val-_]?).getD false=_
    rw [Nat.add_sub_cancel_left]
    exact (show ∀s : Fin 3,((bits "011")[s.val]?).getD false=decide (s.val≠0) by decide +kernel) j
  · rw [later g (show r.val<(reaches i (n+1)).length from h),a,
      List.getElem?_append_right (by change _≤_+j.val;omega)]
    change ((bits "011")[_+j.val-_]?).getD false=_
    rw [Nat.add_sub_cancel_left]
    exact (show ∀s : Fin 3,((bits "011")[s.val]?).getD false=decide (s.val≠0) by decide +kernel) j

/-- On each recurrent input the same column reads all three fresh
bits in order, indefinitely. The four delays are 0,1,3,4. -/
theorem recurrent (g : Prepared x i) (z : i∈roots) (m : Nat) (j : Fin 3) :
    run x (visit*(3*m+3+(age i+j.val))+1267) (-619)=decide (j.val≠0) := by
  have a := (appends i z m).1
  have b : run x (visit*(3*m+2)+1267) (-619)=true := by rw [head g,a];rfl
  obtain ⟨r,h,_,_,s⟩ := feedback g (by omega) b j
  rw [a,List.tail_cons,List.length_drop] at h
  rw [h] at s
  exact s

end Screen
end Rule30.TagRelay.Apex.Tag
