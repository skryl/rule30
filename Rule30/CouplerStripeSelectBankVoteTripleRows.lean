import Rule30.CouplerStripeSelectBankVoteTripleMark

/-! Every assignment is a finite literal initial row with
three variable cells. The unmodified original vote circuit is
included. The logical gate inputs are measured later, at opening. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem row (c a b : Bool) (i : Int) :
    seed c a b i=(if i= -7 then c ^^ (a || !b) else if i= -6 then a ^^ !b else
      if i= -5 then !b else Depth.base true i) := by
  have g := initial c a b
  by_cases l : i< -7
  · rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Depth.origin _ _ (by omega)]
  have y := read g
  by_cases u : i= -7
  · subst i;exact y.1
  by_cases v : i= -6
  · subst i;exact y.2.1
  by_cases w : i= -5
  · subst i;exact y.2.2
  rw [if_neg u,if_neg v,if_neg w]
  exact east g _ (by omega)

theorem included : seed false false true=Depth.base true := by
  funext i
  rw [row]
  split
  · rw [Depth.origin _ _ (by omega)];rfl
  split
  · rw [Depth.origin _ _ (by omega)];rfl
  split
  · rw [Depth.origin _ _ (by omega)];rfl
  rfl

theorem finite (c a b : Bool) : Flow.Patch (seed c a b) (Depth.base true) (-5) 3 := by
  intro r u
  unfold Flow.site at u
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Rule30.WriteChain.Select.Bank.Vote.Triple
