import Rule30.TransitLinkTape

/-!
An infinite sequence of scheduled links. At each step the two
leading raw values are the old control and the next datum. Their XOR
is observed at a physical write in the current slot, and later at
exactly the same moving address as the next control. No readout
chooses a live branch or alters the evolution.
-/
namespace Rule30.Transit.Link
open Arithmetic (Tape)
open Ruler (frame)

def visit (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) : Nat → Nat
  | 0 => q
  | n+1 => route (bias x p r (i+n)) (visit x p r i q n)

def state (x : Row) (p : Nat) (r : Nat → Int) (i q n : Nat) : Tape :=
  memory x p r (i+n) 0 (visit x p r i q n)

def tick (x : Row) (p : Nat) (r : Nat → Int) (i q n : Nat) :=
  time p (i+n) (visit x p r i q n)

def control (x : Row) (p : Nat) (r : Nat → Int) (i q n : Nat) :=
  state x p r i q n 0

def datum (x : Row) (p : Nat) (r : Nat → Int) (i q n : Nat) :=
  state x p r i q n 1

variable {x : Row} {p i : Nat} {r : Nat → Int}

theorem Level.more (h : Level x p r i) (n : Nat) : Level x p r (i+n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.next

theorem visit.add (x : Row) (p : Nat) (r : Nat → Int) (i q k n : Nat) :
    visit x p r i q (k+n)=visit x p r (i+k) (visit x p r i q k) n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [← Nat.add_assoc k,visit,visit,ih,← Nat.add_assoc i]

theorem state.raw (x : Row) (p : Nat) (r : Nat → Int) (i q n j : Nat) :
    state x p r i q n j=frame x (tick x p r i q n) (r (i+n+j)) := by
  rw [state,memory.raw,show time p (i+n) (visit x p r i q n)+0=tick x p r i q n by rfl]

theorem state.drop (x : Row) (p : Nat) (r : Nat → Int) (i q k n : Nat) :
    state x p r i q (k+n)=state x p r (i+k) (visit x p r i q k) n := by
  rw [state,state,visit.add,Nat.add_assoc]

theorem Level.step (h : Level x p r i) (q n : Nat) :
    state x p r i q (n+1)=action x p r (i+n) (state x p r i q n) :=
  ((h.more n).simulates _).symm

theorem Level.scan (h : Level x p r i) (q n : Nat) :
    control x p r i q (n+1)=(control x p r i q n ^^ datum x p r i q n) := by
  unfold control datum
  rw [h.step,action,(h.more n).head,Bool.xor_comm];rfl

theorem Level.physical (h : Level x p r i) (q n : Nat) :
    let T := tick x p r i q n
    let U := tick x p r i q (n+1)
    let D := delay x p r (i+n)
    let j := r (i+n+1)
    T<T+D ∧ T+D<U ∧
      frame x (T+D) j=(frame x T (r (i+n)) ^^ frame x T j) ∧
      frame x U j=frame x (T+D) j := by
  have g := h.more n
  let k := visit x p r i q n
  have f := g.schedule k
  refine ⟨f.1,f.2.1,?_,g.pass k⟩
  exact (g.cnot k).trans (Bool.xor_comm _ _)

/-- Between selected gates all higher data remain recoverable.
The consumed control is provided as one extra bit to the inverse. -/
theorem Level.reverse (h : Level x p r i) (q n : Nat) :
    restore x p r (i+n) (control x p r i q n) (state x p r i q (n+1))=
      tail (state x p r i q n) := by
  rw [h.step,action,control,((h.more n).undo _ _).1]

end Rule30.Transit.Link
