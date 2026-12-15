import Rule30.TwoNineDevice

/-! Two trits at one packet. The low trit is X and the high trit Y. -/
namespace Rule30.Two.Feedback.Nine

abbrev Trit := Fin 3

def pair (x y : Trit) : State := ⟨x.val+3*y.val,by omega⟩
def low (s : State) : Trit := ⟨s.val%3,by omega⟩
def high (s : State) : Trit := ⟨s.val/3,by omega⟩

@[simp] theorem low_pair (x y : Trit) : low (pair x y)=x := by decide +revert +kernel
@[simp] theorem high_pair (x y : Trit) : high (pair x y)=y := by decide +revert +kernel
@[simp] theorem pair_low_high (s : State) : pair (low s) (high s)=s := by decide +revert +kernel

theorem pair_eq {x y a b : Trit} : pair x y=pair a b ↔ x=a ∧ y=b := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg low h,by simpa using congrArg high h⟩
  rintro ⟨rfl,rfl⟩
  rfl

end Rule30.Two.Feedback.Nine
