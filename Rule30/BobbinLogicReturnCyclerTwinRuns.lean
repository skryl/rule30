import Rule30.BobbinLogicReturnCyclerTwinSpan

/-! Read either edge of the normalized active register. Twenty-five
adjacent cells at cursor four make the same neutral staircase at
either edge. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
set_option Elab.async false
set_option maxRecDepth 20000

variable {w : Tape} {p : Digit} {n m : Nat}

theorem endingSplit (p : Digit) (m n : Nat) :
    ∃ v, ending p (m+n)=v++ending p n := by
  induction n generalizing p with
  | zero => exact ⟨_,by rw [Nat.add_zero,ending,List.append_nil]⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih (previous true p)
    exact ⟨v,by rw [Nat.add_succ,ending,ending,e,List.append_assoc]⟩

theorem endBound (e : n≤trail true p w) : ∃ v, w=v++ending p n := by
  obtain ⟨v,t,h⟩ := origin true p w
  have l := congrArg List.length t
  simp only [List.length_append,List.length_reverse] at l
  have j : trail true p w=v.length := by unfold trail;omega
  rw [j] at e
  obtain ⟨a,g⟩ := endingSplit p (v.length-n) n
  rw [Nat.sub_add_cancel e] at g
  exact ⟨_,by rw [h.spell,g,←List.append_assoc] at t; exact t⟩

theorem endingBlocks (m : Nat) : ending 4 (25*m)=rep stair m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,shift,ih,rep.back]

theorem frontBlocks (m : Nat) : start true 4 (25*m)=rep stair m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,rep]
    iterate 25 rw [show ∀n : Nat, n+1=n.succ from fun _ => rfl,start]
    exact congrArg (List.append stair) ih

theorem lastBlocks (w : Tape) :
    ∃ v, w=v++rep stair (trail true 4 w/25) := by
  rw [←endingBlocks]
  exact endBound (by omega)

theorem firstBlocks (w : Tape) :
    ∃ v, w=rep stair (lead true 4 w/25)++v := by
  rw [←frontBlocks]
  exact beginBound (by omega)

theorem unitFlow (p : Digit) (n : Nat) :
    Gap true p (send p (Five.store n)).ones (send p (Five.store n)).write ∧
    (send p (Five.store n)).ones.length=n := by
  have a : ∀i : Digit, (send i Five.unit).ones=[i+1] ∧
      (send i Five.unit).write=onward true i := by decide
  induction n generalizing p with
  | zero => exact ⟨.nil _,rfl⟩
  | succ n ih =>
    rw [Five.store,rep,send.append]
    simp only [(a _).1,(a _).2,pre,List.cons_append,List.nil_append,List.length_cons]
    exact ⟨.cons (ih _).1,congrArg Nat.succ (ih _).2⟩

theorem emitted (p : Digit) (n : Nat) :
    (send p (Five.store n)).ones=start true p n := by
  have a : ∀i : Digit, (send i Five.unit).ones=[i+1] ∧
      (send i Five.unit).write=onward true i := by decide
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Five.store,rep,send.append]
    simp only [(a _).1,(a _).2,pre,List.cons_append,List.nil_append,start]
    exact congrArg (List.cons (p+1)) (ih _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
