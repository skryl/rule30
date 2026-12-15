import Rule30.CompassGrowthCounterLineInput

/-!
A two-counter program with two instruction words per round. Each
word has arbitrary operations. Their full-round register maps agree,
but intermediate operations and amounts can diverge. Both final tests
select a new word. Every low-arm DECX can halt on its zero exit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms

/-- Normal and zero select the next word on its final instruction. -/
abbrev Cell := Latch.Cell
abbrev Program (k : Nat) := Bool → Phase k → Cell
abbrev PC (k : Nat) := Option (Phase k × Bool)
abbrev State (k : Nat) := Two.Config (PC k)

variable {k : Nat} (p : Program k)

def ops (b : Bool) : Ops k := fun q => (p b q).op

structure Valid : Prop where
  guard : ops p false (slot k 0)=.decX
  left : ∀ q,ops p false q≠.incX
  equal : profile (ops p false) (k+1)=profile (ops p true) (k+1)

def pick (q : Phase k) (b zero : Bool) :=
  if q.val=k then if zero then (p b q).zero else (p b q).normal else b

def exit (q : Phase k) (b zero : Bool) :=
  !b && decide (ops p b q=.decX) && zero

def dest (q : Phase k) (b zero : Bool) : PC k :=
  if exit p q b zero then none else some (next q,pick p q b zero)

def instruction (q : Phase k) (b : Bool) : Two.Instr (PC k) :=
  let n := dest p q b false
  let z := dest p q b true
  match ops p b q with
  | .incX => .incX n
  | .incY => .incY n
  | .decX => .decX n z
  | .decY => .decY n z

def machine : PC k → Two.Instr (PC k)
  | none => .halt
  | some (q,b) => instruction p q b

theorem stopped (s : State k) : Two.stopped (machine p) s ↔ s.pc=none := by
  rw [Two.stopped]
  cases s.pc with
  | none => exact iff_of_true rfl rfl
  | some pair =>
    rcases pair with ⟨q,b⟩
    rw [machine,instruction]
    cases ops p b q <;> simp

def used (i : Nat) := (profile (ops p false) i).x.debit

variable (m : Money)

def candidate (i : Nat) (b : Bool) : State k :=
  let r := memory (ops p b) m i
  ⟨some (slot k i,b),r.x,r.y⟩

def incoming (k : Nat) (b : Bool) : State k := ⟨some (slot k 0,b),m.x,m.y⟩

def test (i : Nat) (b : Bool) := flags (ops p b) m i

def route (i : Nat) (b : Bool) := pick p (slot k i) b (test p m i b)

def release (i : Nat) (b : Bool) := exit p (slot k i) b (test p m i b)

def transition (i : Nat) (b : Bool) :=
  if !b && decide (m.x<used p (i+1)) then false else route p m i b

def stream : Stream := fun i => driver (transition p m i)

theorem flag (i : Nat) (b : Bool) :
    test p m i b=(ops p b (slot k i)).flag (memory (ops p b) m i) :=
  Pairing.test _ _ _

theorem last {i : Nat} (h : (slot k i).val=k) : slot k (i+1)=slot k 0 := by
  rw [←advance,next,h]
  exact wraps k 0

theorem entry (n : Nat) : slot k (n*(k+1))=slot k 0 := skip k n 0

namespace Valid
variable {p} (h : Valid p)
include h

theorem same {i : Nat} (e : slot k i=slot k 0) (a b : Bool) :
    memory (ops p a) m i=memory (ops p b) m i := by
  have u : i%(k+1)=0 := by simpa [slot] using congrArg Fin.val e
  have w : i=i/(k+1)*(k+1) := by
    have := Nat.mod_add_div i (k+1)
    rw [u,Nat.zero_add,Nat.mul_comm] at this
    exact this.symm
  rw [w,fields,fields]
  cases a <;> cases b <;> simp only [h.equal]

theorem select (i : Nat) (b : Bool) :
    memory (ops p (route p m i b)) m (i+1)=memory (ops p b) m (i+1) := by
  by_cases f : (slot k i).val=k
  · exact h.same m (last f) _ _
  rw [route,pick,if_neg f]

theorem progress (i : Nat) (b : Bool) :
    Two.step (machine p) (candidate p m i b)=
      if release p m i b then {candidate p m (i+1) b with pc := none}
      else candidate p m (i+1) (route p m i b) := by
  rw [Two.step,candidate,candidate,candidate,h.select,update,release,route,flag]
  simp only [machine,instruction,dest,advance]
  cases g : ops p b (slot k i) <;> simp only [Op.flag,Op.act,decide_eq_true_eq] <;>
    split <;> simp_all [exit]
  all_goals split <;> cases b <;> simp_all

end Valid
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
