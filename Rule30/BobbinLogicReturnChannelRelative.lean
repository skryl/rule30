import Rule30.BobbinLogicReturnChannelSize

/-! A block need not use identical phase codes for entry and exit.
Choose any reference word covering every offered exit. Its inverse
on this finite depth brings each output back to the input code. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act inv)
set_option Elab.async false

def covered (xs : List Tape) (r u : Tape) :=
  ∀s∈xs,∃t∈xs,act u s=act r t

def width (xs : List Tape) (n : Nat) := ∀s∈xs,s.length=n

variable {xs : List Tape} {r u v s : Tape} {n : Nat}

theorem returns (w : width xs n) (a : covered xs r u) : holds xs (u++inv n r) := by
  intro s e
  obtain ⟨t,b,h⟩ := a s e
  rw [Action.append,h,←Action.append,(Action.inverse r t n (w _ b)).1]
  exact b

theorem cover (xs : List Tape) (r : Tape) : covered xs r r :=
  fun s e => ⟨s,e,rfl⟩

theorem same (w : width xs n) (a : covered xs r u) (b : s∈xs)
    (e : xs.length<5) : act u s=act r s := by
  have z := constant (returns w a) b e
  have d := (Action.inverse r s n (w _ b)).1
  rw [Action.append] at z d
  exact Stack.Countdown.cancel (z.trans d.symm)

theorem order (w : width xs n) (a : covered xs r u) (b : covered xs r v)
    (c : s∈xs) (e : xs.length<25) :
    act (u++inv n r++v) s=act (v++inv n r++u) s := by
  have h := commute (returns w a) (returns w b) c e
  rw [←List.append_assoc,←List.append_assoc,Action.append _ (inv n r),
    Action.append _ (inv n r)] at h
  exact Stack.Countdown.cancel h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
