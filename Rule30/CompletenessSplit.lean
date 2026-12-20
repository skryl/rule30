import Rule30.CompletenessSplitFive
import Rule30.CompletenessSplitTwelve

/-!
Answers to Questions 5.6 and 5.9 in arXiv:2610.34096v1. The two
separations already hold for k = 2 under two-step nilpotence. Neither
witness is an elementary cellular automaton. Rule 30 is a separate
case, with its own unrestricted compiler in Rule30.SelectorAtlas.
-/
namespace Rule30.CompletenessSplit

theorem question_5_6 : ∃ f : Rule 5,
    Dies f ∧ Universal f ∧ Cyclic f ∧ ¬ Strong f ∧ ¬ StrongCyclic f :=
  ⟨Five.rule, Five.dies, Five.split⟩

theorem question_5_9 : ∃ f : Rule 12,
    Dies f ∧ StrongCyclic f ∧ ¬ Strong f :=
  ⟨Twelve.rule, Twelve.dies, Twelve.split⟩

end Rule30.CompletenessSplit
