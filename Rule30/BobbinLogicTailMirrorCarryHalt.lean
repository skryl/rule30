import Rule30.BobbinLogicTailMirrorCarryGate

/-! Two direct low-bit predicates and one exact zero test on the entire
unbounded bank. The positive cases exhaust the original binary source.
The negative cases are live at all future dates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

theorem clearAll (n : Nat) : drains ⟨1,ones n⟩ := by
  have a : send 1 (ones n)=⟨1,List.replicate n 3⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ones,List.replicate_succ,List.replicate_succ]
      exact congrArg (pre [3]) ih
  have c := Release.addAge [] n 1
  rw [List.append_nil,send.nil] at c
  refine ⟨2,?_⟩
  change (turn (send 1 (ones n))).ones=[]
  rw [a]
  exact congrArg State.ones c

theorem survive {d : Digit} (f : Safe 0 d) (n : Nat) : ¬drains ⟨0,ones n++[d]⟩ := by
  apply live (.inl rfl) _ (by simp)
  exact fun i e => (List.mem_append.mp e).elim
    (fun h => by have y := (List.mem_replicate.mp h).2;subst i;decide)
    (fun h => by rw [List.mem_singleton.mp h];exact f)

theorem low (r : Bank) :
    (drains (result r .clear []) ↔ r.low=false) ∧
    (drains (result r .set []) ↔ r.low=true) := by
  rcases r with ⟨n,b⟩
  cases b <;> simp only [result,cursor,last,pre,send.nil,Bool.false_eq_true,if_false,
    if_true,List.append_nil,←ones_one,←ones_add] <;>
    simp [clearAll,survive (d:=0) (by decide),survive (d:=2) (by decide)]
where
  ones_one : ones 1=[1] := rfl

theorem zero (r : Bank) : drains (result r .zero []) ↔ r.value=0 := by
  rcases r with ⟨n,b⟩
  cases b with
  | true =>
    simpa [result,pre,cursor,last,send.nil,Bank.value] using
      iff_of_false (survive (d:=0) (by decide) n) (Nat.succ_ne_zero n)
  | false =>
    simp only [result,pre,cursor,last,send.nil,Bank.value,Bool.false_eq_true,if_false,
      List.append_nil,Bool.toNat_false,Nat.add_zero]
    cases n with
    | zero => exact iff_of_true ⟨0,rfl⟩ rfl
    | succ m =>
      have s : Over (Safe 4) (ones (m+1)) := fun i h => by
        rw [(List.mem_replicate.mp h).2]
        decide
      exact iff_of_false (live (.inr rfl) s (by simp [ones])) (Nat.succ_ne_zero _)

theorem test (r : Bank) (t : List Op) :
    ((∃i,line source (word r t .clear []) i=[]) ↔ (execute r t).low=false) ∧
    ((∃i,line source (word r t .set []) i=[]) ↔ (execute r t).low=true) ∧
    ((∃i,line source (word r t .zero []) i=[]) ↔ (execute r t).value=0) := by
  rw [halt,halt,halt]
  exact ⟨(low _).1,(low _).2,zero _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
