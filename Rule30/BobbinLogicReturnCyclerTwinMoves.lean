import Rule30.BobbinLogicReturnCyclerTwinFirst

/-! Test complete Turing moves. There is no intermediate control
state. Blank is zero, including outside a stored finite stack.
Every move observes both neighboring symbols. At a terminal
destination no future control word is required. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
set_option Elab.async false

def cell (b : Bool) : Nat := if b then 1 else 0

def number (k : Nat) : List Bool → Nat
  | [] => 0
  | b::w => k * number k w + cell b

theorem reading (k : Nat) (w : List Bool) :
    number k w=k * number k w.tail + cell (w.headD false) := by
  cases w with
  | nil => simp [number,cell]
  | cons => rfl

theorem writing (k : Nat) (b : Bool) (w : List Bool) :
    number k (b::w)=k*k*number k w.tail+(k*cell (w.headD false)+cell b) := by
  rw [number,reading k w,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

structure Program (σ : Type) where
  radix : Nat
  period : Nat
  layout : σ → Bool → Frame

variable {σ : Type} (p : Table σ) (u : Program σ)

def memory (c : Config σ) :=
  word (u.layout c.state c.head) (number u.radix c.west) (number u.radix c.east)

def Ready (c : Config σ) (z : State) :=
  Outcome (p c.state c.head).isSome z (memory u c)

def branch (s : σ) (b : Bool) (d : Move σ) (r v : Bool) :=
  let k := u.radix
  let i := if d.left then r else v
  let f := adjust (u.layout s b) k (cell r) k (cell v)
  let g := u.layout d.state i
  let target := if d.left then adjust g 1 0 (k*k) (k*cell v+cell d.write)
    else adjust g (k*k) (k*cell r+cell d.write) 1 0
  passage u.period (p d.state i).isSome f target

instance (s : σ) (b : Bool) (d : Move σ) (r v : Bool) :
    Decidable (branch p u s b d r v) := by unfold branch;infer_instance

def instruction (s : σ) (b : Bool) :=
  match p s b with
  | none => True
  | some d => ∀r v, branch p u s b d r v

instance (s : σ) (b : Bool) : Decidable (instruction p u s b) := by
  unfold instruction
  split <;> infer_instance

def passes := 2≤u.radix ∧ 0<u.period ∧ ∀s b, instruction p u s b

instance {n : Nat} (p : Table (Fin n)) (u : Program (Fin n)) :
    Decidable (passes p u) := by unfold passes;infer_instance

variable {p u} {c : Config σ} {z : State} {d : Move σ}

theorem Ready.read (e : Ready p u c z) :
    (children z.ones)[2]?=some true ↔ p c.state c.head=none := by
  rw [Outcome.read e]
  cases p c.state c.head <;> simp

theorem Ready.next (e : Ready p u c z) (a : passes p u) (h : p c.state c.head=some d) :
    Ready p u (Turing.advance d c) (turns z u.period) := by
  obtain ⟨w,i,j⟩ := e.1 (by rw [h];rfl)
  have q := a.2.2 c.state c.head
  rw [instruction,h] at q
  have t := q (c.west.headD false) (c.east.headD false)
  let k := u.radix
  have g : memory u c =
      word (adjust (u.layout c.state c.head) k (cell (c.west.headD false))
        k (cell (c.east.headD false))) (number k c.west.tail) (number k c.east.tail) := by
    rw [memory,adjusted,reading u.radix c.west,reading u.radix c.east]
  rw [g] at j
  rw [i]
  have z := arrives t j
  cases g' : d.left <;>
    simpa only [Ready,memory,Turing.advance,Turing.step,g',Bool.false_eq_true,if_false,if_true,adjusted,
      Nat.one_mul,Nat.add_zero,writing] using z

def detected (u : Program σ) (z : State) (n : Nat) :=
  ∃j≤n, (children (turns z (u.period*j)).ones)[2]?=some true

theorem later (u : Program σ) (z : State) (n : Nat) :
    detected u z (n+1) ↔
      (children z.ones)[2]?=some true ∨ detected u (turns z u.period) n := by
  have f (j : Nat) : turns z (u.period*(j+1))=turns (turns z u.period) (u.period*j) := by
    rw [Nat.mul_succ,Nat.add_comm,turns.add]
  constructor
  · rintro ⟨(_|j),h,k⟩
    · rw [Nat.mul_zero,turns] at k
      exact .inl k
    · rw [f] at k
      exact .inr ⟨j,by omega,k⟩
  · rintro (h|⟨j,i,g⟩)
    · exact ⟨0,by omega,by rw [Nat.mul_zero,turns];exact h⟩
    · exact ⟨j+1,by omega,by rw [f];exact g⟩

theorem recognizes (a : passes p u) (e : Ready p u c z) (n : Nat) :
    detected u z n ↔ HaltsBy p c n := by
  induction n generalizing c z with
  | zero =>
    simpa only [detected,Nat.le_zero,Nat.mul_zero,turns,HaltsBy,exists_eq_left] using e.read
  | succ n ih =>
    rw [later,e.read,HaltsBy]
    cases h : p c.state c.head with
    | none => simp
    | some d => simpa using ih (e.next a h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
