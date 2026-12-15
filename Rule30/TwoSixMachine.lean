import Rule30.TwoSix

/-!
The low digit and current instruction select one of five uniform
radius-one rules and the next label. Every other output digit uses
that same selection. This is a digital specification, separate from
the binary Rule 30 implementation problem.
-/
namespace Rule30.Two.Six
variable {Q : Type}

structure State (Q : Type) where
  pc : Q
  data : Word

def select (q : Q) (d : Nat) : Instr Q → Q × Mode
  | .incX a => (a,.twice)
  | .incY a => (a,.triple)
  | .decX a b => if d%2=0 then (a,.half) else (b,.stay)
  | .decY a b => if d%3=0 then (a,.third) else (b,.stay)
  | .halt => (q,.stay)

def next (p : Q → Instr Q) (s : State Q) : State Q :=
  let u := select s.pc (s.data 0) (p s.pc)
  ⟨u.1,update u.2 s.data⟩

def done (p : Q → Instr Q) (s : State Q) := p s.pc=.halt

def encode (c : Config Q) : State Q := ⟨c.pc,digit (Prime.pack c.x c.y)⟩

theorem first (x y : Nat) :
    (digit (Prime.pack x y) 0%2=0 ↔ x≠0) ∧
    (digit (Prime.pack x y) 0%3=0 ↔ y≠0) := by
  rw [low,← Prime.testX x y,← Prime.testY x y]
  omega

theorem action (p : Q → Instr Q) (c : Config Q) :
    next p (encode c)=encode (step p c) := by
  obtain ⟨q,x,y⟩ := c
  simp only [next,step,encode,local_digit]
  cases p q with
  | halt => rfl
  | incX a => rw [Prime.incX];rfl
  | incY a => rw [Prime.incY];rfl
  | decX a b =>
    simp only [select,(first x y).1]
    cases x with
    | zero => rfl
    | succ x =>
      simp [arithmetic,Prime.incX,Nat.mul_div_cancel_left]
  | decY a b =>
    simp only [select,(first x y).2]
    cases y with
    | zero => rfl
    | succ y =>
      simp [arithmetic,Prime.incY,Nat.mul_div_cancel_left]

theorem trajectory (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    iterateSource (next p) (encode c) k=encode (iterateSource (step p) c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [iterateSource,action,ih,iterateSource]

theorem equivalent (p : Q → Instr Q) (c : Config Q) :
    Halts (step p) (stopped p) c ↔ Halts (next p) (done p) (encode c) := by
  apply exists_congr
  intro k
  rw [trajectory]
  rfl

def lift {p : Q → Instr Q} {d : Detector} (h : Simulation (next p) (done p) d) :
    Realizes p d where
  Rel c z := h.Rel (encode c) z
  finish := fun {_ _} g a => h.finish g a
  advance := by
    intro c z g a
    obtain ⟨k,b,r,f⟩ := h.advance g a
    rw [action] at r
    exact ⟨k,b,r,f⟩

end Rule30.Two.Six
