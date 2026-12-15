import Rule30.QuickLibraryLookupStream

/-!
The finite question and its full table recur on the same orbit. At
each return, these cells and the launch are restored before any of
the repeated decisions are made. The observing site moves east
between such returns.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace

def again (n m : Nat) := Braid.visit (10*n+3) m

def viewFrom (x : Row) (u : Nat) := Carrier.here (run x u) (↑u)

variable {x y : Row} {a : Bool} {s : List Record} {p : Table}

theorem copy_bed {j : Int} {t : Nat} {w : List Tile}
    (h : Bed x j t w) (eq : ∀ i, j-↑(span w)≤i → y i=x i) : Bed y j t w := by
  induction w generalizing j with
  | nil => trivial
  | cons u w ih =>
    rw [Bed]
    rw [span] at eq
    constructor
    · intro i hi
      rw [eq _ (by omega)]
      exact h.head i hi
    exact ih h.tail (fun i lo => eq i (by omega))

theorem Query.copy (h : Query x a s p) (eq : ∀ i, low s.length≤i → y i=x i) :
    Query y a s p := by
  constructor
  · intro i hi
    rw [eq _ (by unfold low origin;omega)]
    exact h.header i hi
  · apply copy_bed h.body
    intro i hi
    rw [script_width] at hi
    exact eq _ (by unfold low;unfold origin at hi;omega)
  apply copy_bed h.table
  intro i hi
  rw [cells_width] at hi
  exact eq _ (by unfold low;omega)

theorem restored (a : Bool) (s : List Record) (p : Table) (m : Nat) :
    Query (viewFrom (machine.row (encode a s p)) (again s.length m)) a s p := by
  rw [encoded]
  apply (loaded a s p).copy
  intro i hi
  rw [viewFrom,Carrier.here,Int.add_comm]
  exact (blank a s p).restore (10*s.length+3) m i
    (by unfold foot origin;unfold low capacity at hi;omega)

theorem views (x : Row) (u t : Nat) :
    run (viewFrom x u) t=Carrier.here (run x (u+t)) (↑u) := by
  rw [viewFrom,Carrier.translated,run_add]

theorem replay (a : Bool) (s : List Record) (p : Table) (m : Nat) :
    let x := machine.row (encode a s p)
    let u := again s.length m
    let t := u+contact a s
    Has (run x t) (↑u) 10 Pace.pulse ∧
    run x (t+1) (↑u-10)=p (score a s) ∧
    run x (t+13) (↑u-1)=(!(p (score a s))) ∧ run x (t+13) (↑u)=p (score a s) := by
  let u := again s.length m
  have h := (restored a s p m).read
  have tag := (Pace.fires _).mp h.2.1
  have answer := h.2.2
  simp only [views,Carrier.here,Int.add_zero,Int.add_neg_eq_sub,←Nat.add_assoc] at answer
  rw [views] at tag
  refine ⟨?_,answer⟩
  intro i hi
  have k := tag i hi
  rwa [Int.zero_add,Carrier.here] at k

theorem unbounded (n m : Nat) : m≤again n m :=
  Nat.le_mul_of_pos_right _ (positive _)

end Rule30.Quick.Seven.Library.Braid.Lookup
