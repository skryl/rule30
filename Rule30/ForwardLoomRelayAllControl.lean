import Rule30.ForwardLoomRelayAllTokens

/-! Read the literal suffix from its original slots. A command
depends on the raw current bit. The starting orientation is set by
the physical launcher and the input length. -/
namespace Rule30.ForwardLoom.RelayAll
open Switch (State Command applyTo)

def inspect (p : Phase) (b : Bool) : Command := fun s =>
  if b then if p=1 then .first else turn s (decide (p=2)) else s

def control (p : Phase) : Word → List Command
  | [] => []
  | b::w => inspect p b :: control (p+1) w

def check (q : Bool) : Command := fun s => if s=tag q then .third else .first
def test (p : Phase) (w : Word) (q : Bool) := control p w ++ [check q]
def runTest (u : List Command) (s : State) := u.foldl applyTo s=.first

theorem folded (p : Phase) (w : Word) (s : State) :
    (control p w).foldl applyTo s=
      if direct p w then .first else (writes p w).foldl turn s := by
  induction w generalizing p s with
  | nil => rfl
  | cons b w ih =>
    rw [control,List.foldl_cons,ih,applyTo,inspect,direct,writes]
    rcases phases p with rfl|rfl|rfl <;> cases b <;> simp [hold]

theorem verified (p : Phase) (w : Word) (b q : Bool) :
    runTest (test p w q) (tag b) ↔ direct p w=true ∨ value b (writes p w)≠tag q := by
  rw [runTest,test,List.foldl_append,folded,List.foldl_cons,List.foldl_nil,applyTo,check]
  cases e : direct p w <;> cases q <;> simp [value,tag]

theorem survives (p : Phase) (w : Word) (q : Bool) : runTest (test p w q) .first := by
  rw [runTest,test,List.foldl_append,folded,hold]
  cases q <;> simp [applyTo,check,tag]

theorem amount (p : Phase) (w : Word) (q : Bool) : (test p w q).length=w.length+1 := by
  have e (p : Phase) : (control p w).length=w.length := by
    induction w generalizing p with
    | nil => rfl
    | cons b w ih => rw [control,List.length_cons,List.length_cons,ih]
  rw [test,List.length_append,e];rfl

def seed : Command := fun s => if s=.first then .third else .second

def required (q : Phase) (a : Bool) (p : Phase) (w : Word) :=
  direct p w=true ∨ Reach q (unpack (if a then false::writes p w else writes p w))

theorem zero (a : Bool) (p : Phase) (w : Word) :
    runTest (seed::test p w false) (Feed.state a) ↔ required 0 a p w := by
  change runTest (test p w false) (seed (Feed.state a)) ↔ _
  rw [show seed (Feed.state a)=tag a by cases a <;> rfl, verified,required,
    show (0:Phase)=slot false from rfl,criterion]
  cases a <;> rfl

/-- If the first bit is one and the next pass begins at slot one,
a mark is forced. The final bit of the remainder may be complemented
on that branch. This leaves identical controls on the Relay pair. -/
def complement : Word → Word
  | [] => []
  | [b] => [!b]
  | b::c::w => b::complement (c::w)

def rest (a : Bool) (w : Word) := if a then complement w else w

theorem sizeComplement (z : Word) : (complement z).length=z.length := by
  match z with
  | [] => rfl
  | [_] => rfl
  | b::c::z => rw [complement,List.length_cons,sizeComplement (c::z)];rfl

theorem one (a : Bool) (p : Phase) (w : Word) :
    runTest (test p (rest a w) true) (Feed.state a) ↔ required 1 a p w := by
  cases a
  · change runTest (test p w true) (tag true) ↔ _
    rw [verified,required,show (1:Phase)=slot true from rfl,criterion]
    rfl
  refine iff_of_true (survives _ _ _) (Or.inr ?_)
  change Reach (slot true) (token false++unpack (writes p w))
  rw [step]
  exact Or.inl (by decide)

end Rule30.ForwardLoom.RelayAll
