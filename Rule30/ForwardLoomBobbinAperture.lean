import Rule30.ForwardLoomBobbinReport

/-! Each data selector is literally X ... Y or Y ... X.
The interior is identical and both orders have the same length.
The two orders can implement arbitrary independent actions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

def up (us : Tape) := us.map (·+1)

theorem sendUp (xs : Tape) (p : Digit) :
    (send (p+1) xs).ones=up (send p xs).ones := by
  induction xs generalizing p with
  | nil => rfl
  | cons r xs ih =>
    have f (j r : Digit) : put (j+1) r=up (put j r) ∧ next (j+1) r=next j r+1 :=
      by decide +revert
    rw [send.cons,send.cons,(f _ _).1,(f _ _).2]
    simp only [up,pre,List.map_append]
    rw [ih]
    rfl

theorem countUp (u : Word) (p : Digit) :
    count (p+1) u=⟨(count p u).write+1,up (count p u).ones⟩ := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
    cases x
    · exact ih (p+1)
    rw [count,count,ih]
    rfl

def core (k : Nat) (x y : Tape) := choose k (inv k c++x) (y++inv k c)
def interior (k : Nat) (x y : Tape) := steer 1 0 (send 0 (core k x y)).ones
def slotCode (k : Nat) (x y : Tape) (v : Bool) := (!v)::(interior k x y++[v])

theorem slotCode.length (k : Nat) (x y : Tape) (v : Bool) :
    (slotCode k x y v).length=(interior k x y).length+2 := by
  rw [slotCode,List.length_cons,List.length_append,List.length_singleton]

theorem symmetric (k : Nat) (x y : Tape) :
    count 1 (slotCode k x y false)=⟨1,c++(send 0 (core k x y)).ones⟩ ∧
    count 1 (slotCode k x y true)=⟨1,(send 1 (core k x y)).ones++c⟩ := by
  have q : count 1 (interior k x y)=⟨0,(send 0 (core k x y)).ones⟩ := chosen _ _ _
  have f : count 2 (interior k x y)=⟨1,(send 1 (core k x y)).ones⟩ := by
    have t := countUp (interior k x y) 1
    rw [q] at t
    rw [show (1 : Digit)=(0:Digit)+1 from rfl,sendUp]
    exact t
  constructor
  · change pre [2] (count 1 (interior k x y++[false]))=_
    rw [count.append,q]
    simp [pre,count,c]
  change count 2 (interior k x y++[true])=_
  rw [count.append,f]
  rfl

theorem slotCode.action (k : Nat) (x y : Tape) (v : Bool) :
    (count 1 (slotCode k x y v)).write=1 ∧
    Near k 0 (count 1 (slotCode k x y v)).ones (if v then y else x) := by
  have a : Near k 0 (send 0 (core k x y)).ones (inv k c++x) :=
    (independent k _ _).falseCase
  have b : Near k 0 (send 1 (core k x y)).ones (y++inv k c) :=
    (independent k _ _).trueCase
  cases v
  · rw [(symmetric _ _ _).1]
    refine ⟨rfl,(a.left c).trans ?_⟩
    simpa only [List.append_assoc,List.nil_append,if_neg (by decide : ¬false=true)] using
      (cancelLR c k 0).right x
  rw [(symmetric _ _ _).2]
  refine ⟨rfl,(b.right c).trans ?_⟩
  simpa only [List.append_assoc,List.append_nil,if_true] using (cancelRL c k 0).left y

end Rule30.ForwardLoom.Bobbin.Fifo.Action
