import Rule30.DoubleTapePentPrimeWord

/-!
One flipped quotient digit leaves a permanent difference in the
two-bit register. Any two consecutive later quotient writes differ
at least once between the natural and intervened orbits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback
set_option Elab.async false

def charge (x : Row) := (stored x).toNat+(carry x).toNat
def altered (k : Nat) (x : Row) := Recurrent.frame ((Front.Receiver.cell k).edit x) 6

theorem disturb (q : Reg) (b : Bool) :
    weight (next true b q)≠weight (next true (!b) q) := by
  rcases q with ⟨u,v⟩
  decide +revert +kernel

theorem persistent (q r : Reg) (b c : Bool) (h : weight q≠weight r) :
    weight (next true b q)≠weight (next true b r) ∧
    (digit b q≠digit b r ∨ digit c (next true b q)≠digit c (next true b r)) := by
  rcases q with ⟨a,t⟩
  rcases r with ⟨v,w⟩
  decide +revert +kernel

variable {xs ys zs : Word} {q r : Reg} {b c f : Bool} {k : Nat} {x y : Row}

theorem different (xs : Word) (h : weight q≠weight r) :
    weight (finish true xs q)≠weight (finish true xs r) := by
  induction xs generalizing q r with
  | nil => exact h
  | cons b xs ih =>
    rw [finish,finish]
    exact ih (persistent q r b false h).1

theorem final_ne (xs : Word) (b : Bool) (ys : Word) (q : Reg) :
    weight (finish true (xs++b::ys) q)≠weight (finish true (xs++(!b)::ys) q) := by
  rw [finish_append,finish_append,finish,finish]
  exact different ys (disturb (finish true xs q) b)

theorem exact_lost (h : 3∣val (xs++b::ys)) : ¬3∣val (xs++(!b)::ys) := by
  intro a
  have z := final_ne xs b ys empty
  rw [(divides _).mpr h,(divides _).mpr a] at z
  exact z rfl

theorem Live.charge (a : Live k true xs x y q) : Prime.charge x=weight q := by
  rw [Prime.charge,(registers a).1,(registers a).2]
  rfl

theorem Live.no_merge (a : Live k true (b::(ys++xs)) x y q) :
    Prime.charge (advance k ys.length (stroke k x))≠
      Prime.charge (advance k ys.length (altered k x)) := by
  have e : Live k true xs (advance k ys.length (altered k x)) y
      (finish true ys (next true (!b) q)) := a.switched.split
  rw [e.charge,(a.tail.split (ys:=ys) (xs:=xs)).charge]
  exact different ys (disturb q b)

theorem Live.every_pair (a : Live k true (b::(ys++c::f::xs)) x y q) :
    let z := advance k ys.length (stroke k x)
    let e := advance k ys.length (altered k x)
    outputBit k z≠outputBit k e ∨ outputBit k (stroke k z)≠outputBit k (stroke k e) := by
  have p := a.tail.split (ys:=ys) (xs:=c::f::xs)
  have h : Live k true (c::f::xs) (advance k ys.length (altered k x)) y
      (finish true ys (next true (!b) q)) := a.switched.split
  dsimp only
  rw [p.gate.pins.2,h.gate.pins.2,p.tail.gate.pins.2,h.tail.gate.pins.2]
  exact (persistent _ _ c f (different ys (disturb q b))).2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
