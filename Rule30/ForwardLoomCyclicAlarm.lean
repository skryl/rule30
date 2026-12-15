import Rule30.ForwardLoomCyclic

/-!
A stationary temporal word for this one program on *all* finite inputs.
The encoder uses the initial length modulo three to mask input positions.
The latch chain computes the disjunction. Its size is fixed at installation.
-/
namespace Rule30.ForwardLoom.Latch.Cyclic
open CTS (next initial)
open Quick.Seven.Library.Steer.Motor
open Signal (heard matchAt)

/-- Two ordinary gates update the running bit for one input position.
Inactive positions simply pass it through. -/
def gates (r j : Fin 3) : Word → Word
  | [] => []
  | a::u => (!(a && risk r j)) :: true :: gates r (turn j) u

def controls (w : Word) := gates (move 0 w.length) 0 w ++ [true]

def machine (n : Nat) : Encoding where
  left := Landing.machine.left
  right := Landing.machine.right
  start _ := 0
  data w := Line.encode n (controls w) false

theorem gates_length (r j : Fin 3) (w : Word) : (gates r j w).length=2*w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons a u ih => simp only [gates,List.length_cons,ih];omega

theorem controls_length (w : Word) : (controls w).length=2*w.length+1 := by
  rw [controls,List.length_append,gates_length];rfl

theorem gates_append (r j : Fin 3) (u v : Word) :
    gates r j (u++v)=gates r j u++gates r (move j u.length) v := by
  induction u generalizing j with
  | nil => simp [gates,start]
  | cons a u ih =>
    rw [List.cons_append,gates,ih,gates,List.length_cons,rotate]
    rfl

theorem fold (r j : Fin 3) (w : Word) (b : Bool) :
    Line.fold (gates r j w) b=(b || scan r j w) := by
  induction w generalizing j b with
  | nil => simp [gates,scan,Line.fold]
  | cons a u ih =>
    rw [gates,scan]
    change Line.fold (gates r (turn j) u) (result true (result (!(a && risk r j)) b))=_
    rw [ih]
    cases a <;> cases b <;> cases risk r j <;> simp [result]

theorem evaluate (w : Word) :
    Line.evaluate (controls w) false=future (initial target.prog w) := by
  have e (u : Word) (b : Bool) : Line.evaluate (u++[true]) b=Line.fold u b := by
    induction u generalizing b with
    | nil => cases b <;> rfl
    | cons a u ih =>
      rw [List.cons_append,Line.evaluate,ih]
      rfl
  rw [controls,e,fold,Bool.false_or]
  rfl

def ray (n : Nat) (w : Word) := Line.baseRay n (controls w)
def origin (n : Nat) (w : Word) := Line.pin (ray n w) n (controls w)
def phase (n k : Nat) := ticks n * (2*k)

theorem row_eq (n : Nat) (w : Word) :
    (machine n).row w=Landing.machine.row (Line.encode n (controls w) false) := by
  have e (f : Word → Word) (s : Word) :
      ({ Landing.machine with data := f } : Encoding).row s=Landing.machine.row (f s) := by
    funext i
    simp only [Encoding.row,Landing.machine]
  exact e (fun u => Line.encode n (controls u) false) w

theorem installed (n : Nat) (w : Word) :
    Line.Present ((machine n).row w) (ray n w) n (controls w) false := by
  rw [row_eq]
  exact Line.installed n (controls w) false

/-- At every input boundary the literal westward bit is the result
on the prefix already seen. The phase mask uses the length of the
entire initial word. -/
theorem carried (n : Nat) (u v : Word) :
    run ((machine n).row (u++v)) (phase n u.length)
      (origin n (u++v)-↑(phase n u.length))=scan (move 0 (u++v).length) 0 u := by
  have f := installed n (u++v)
  let r := move 0 (u++v).length
  have eq : controls (u++v)=gates r 0 u++(gates r (move 0 u.length) v++[true]) := by
    rw [controls,gates_append,List.append_assoc]
  rw [eq] at f
  have q := f.trace
  rw [←eq,fold,Bool.false_or,Line.count,gates_length] at q
  exact q

theorem silent_before (n : Nat) (w : Word) (t : Nat)
    (ht : t<ticks n*(2*w.length+2)) : ¬matchAt ((machine n).row w) t := by
  apply (installed n w).quiet
  rwa [Line.duration,Line.count,controls_length,←Nat.mul_succ]

/-- On the initial row the two tails are constant across all tapes.
The same three samples at site zero are tested starting at every tick. -/
theorem exact_halt (n : Nat) (w : Word) :
    heard ((machine n).row w) ↔ Halts next target.marked (initial target.prog w) := by
  rw [(installed n w).alarm,evaluate]
  exact (reaches _).symm

end Rule30.ForwardLoom.Latch.Cyclic
