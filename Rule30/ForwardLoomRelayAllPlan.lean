import Rule30.ForwardLoomRelayAllControl

/-! At slot two the first emitted token has a special transition.
The controller treats the first one in the suffix as distinguished.
Leading zeros are stored as neutral operations. -/
namespace Rule30.ForwardLoom.RelayAll
open Switch (State Command applyTo)

def select (p : Phase) : Command :=
  if p=0 then seed else if p=1 then fun _ => .first else id

def offset (p : Phase) : Word → List Command
  | [] => [id,id]
  | false::w => id::offset (p+1) w
  | true::w => id::select p::test (p+1) w (decide (p=0))

theorem two (a : Bool) (p : Phase) (w : Word) :
    runTest (offset p w) (Feed.state a) ↔ required 2 a p w := by
  induction w generalizing p with
  | nil =>
    cases a
    · exact iff_of_false (show (State.third=State.first) → False by decide)
        (fun g => g.elim (show false=true → False by decide) (empty _))
    refine iff_of_true rfl (Or.inr ?_)
    change Reach 2 (unpack [false])
    rw [startTwo]
    decide
  | cons b w ih =>
    cases b
    · rw [offset,required,direct,writes]
      simp only [Bool.and_false,Bool.false_or,Bool.false_eq_true,ite_false]
      exact ih _
    rw [offset]
    change runTest (test (p+1) w (decide (p=0))) (select p (Feed.state a)) ↔ _
    rw [required,direct,writes,if_pos rfl]
    rcases phases p with rfl|rfl|rfl
    · rw [show select 0 (Feed.state a)=tag a by cases a <;> rfl,verified]
      cases a <;> simp only [Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,startTwo] <;>
        simp [tag] <;> rfl
    · exact iff_of_true (survives _ _ _) (Or.inl rfl)
    cases a
    · change runTest (test _ w false) (tag true) ↔ _
      rw [verified]
      simp [startTwo]
    refine iff_of_true (survives _ _ _) (Or.inr ?_)
    change Reach 2 (unpack (false::true::writes (2+1) w))
    rw [startTwo,show true=(!false) from rfl,wrong]
    decide

theorem amountTwo (p : Phase) (w : Word) : (offset p w).length=w.length+2 := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [offset,List.length_cons,ih];rfl
    rw [offset,List.length_cons,List.length_cons,amount];rfl

def branch (q : Phase) (a : Bool) (w : Word) :=
  if q=0 then seed::test 1 w false
  else if q=1 then id::test 1 (rest a w) true
  else offset 1 w

theorem branchResult (q : Phase) (a : Bool) (w : Word) :
    runTest (branch q a w) (Feed.state a) ↔ required q a 1 w := by
  rcases phases q with rfl|rfl|rfl
  · exact zero a 1 w
  · exact one a 1 w
  exact two a 1 w

theorem count (q : Phase) (a : Bool) (w : Word) :
    (branch q a w).length=w.length+2 := by
  rw [branch]
  split
  · rw [List.length_cons,amount]
  split
  · rw [List.length_cons,amount,rest];split <;> simp [sizeComplement]
  exact amountTwo _ _

def plan : Word → List Command
  | [] => [id]
  | b::w => branch (phase 0 (b::w)) b w

def firstBit (w : Word) := w.headD false

theorem size (w : Word) : (plan w).length=w.length+1 := by
  cases w
  · rfl
  rw [plan,count];rfl

theorem classify (w : Word) : runTest (plan w) (Feed.state (firstBit w)) ↔ Reach 0 w := by
  cases w with
  | nil => exact iff_of_false (by unfold runTest;decide) (empty _)
  | cons a w =>
    rw [plan,show firstBit (a::w)=a from rfl,branchResult,required,first,direct,writes]
    simp

end Rule30.ForwardLoom.RelayAll
