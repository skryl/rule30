import Rule30.SevenStream

/-!
Variable instructions in a sparse sequence. A slot can select any
one of two 42-pair programs using a single Boolean variable. The
gaps are chosen so the intervals affected by successive choices are
disjoint in the initial row. Each individual cell is a constant,
a copy of a variable or its complement. No multiple-input gates are
performed by the encoder.
-/
namespace Rule30.Routing.Seven
open Rule30.Packet Op

variable {α : Type}

abbrev Slot := {cs : List Bool // cs.length = 42}

inductive Select (α : Type) where
  | fixed (a : Slot)
  | query (x : α) (a b : Slot)

def Select.get (v : α → Bool) : Select α → Slot
  | .fixed a => a
  | .query x a b => if v x then b else a

/-- The slot number n counts all completed slots, including delays. -/
def delays (n : Nat) := if n = 0 then 0 else 7*n+1
def next (n : Nat) := n + delays n + 1

def span (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => span (next n) k

def pad (n : Nat) := clock (42 * delays n)

def compile (v : α → Bool) (n : Nat) : List (Select α) → List Bool
  | [] => []
  | q::qs => pad n ++ (q.get v).val ++ compile v (next n) qs

theorem size (n : Nat) (v : α → Bool) (qs : List (Select α)) :
    42*n + (compile v n qs).length = 42*span n qs.length := by
  induction qs generalizing n with
  | nil => simp [compile,span]
  | cons q qs ih =>
    rw [compile,List.length_append,List.length_append,pad,clock_length,(q.get v).property,
      List.length_cons,span,← ih]
    unfold next
    omega

theorem bound (n k : Nat) : 3*span n k+1 ≤ 8^k*(3*n+1) := by
  induction k generalizing n with
  | zero => simp [span]
  | succ k ih =>
    have a : 3*next n+1 ≤ 8*(3*n+1) := by unfold next delays; split <;> omega
    rw [span,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ a)

def compute (v : α → Bool) : List (Select α) → State → State
  | [], s => s
  | q::qs, s => compute v qs (result (q.get v).val s)

theorem logical (n : Nat) (v : α → Bool) (qs : List (Select α)) (s : State) :
    result (compile v n qs) s = compute v qs s := by
  induction qs generalizing n s with
  | nil => rfl
  | cons q qs ih =>
    rw [compile,result_append,result_append,pad,show 42*delays n = 7*(6*delays n) by omega,
      id_clock,ih,compute]

def Literal (f : (α → Bool) → Bool) : Prop :=
  (∃ b, ∀ v, f v = b) ∨ (∃ (x : α) (g : Bool → Bool), ∀ v, f v = g (v x))

private theorem one_slot {f : (α → Bool) → Bool} {q : Select α}
    (e : ∀ v w, q.get v = q.get w → f v = f w) : Literal f := by
  cases q with
  | fixed a => exact Or.inl ⟨f (fun _ => false),fun v => e v _ rfl⟩
  | query x a b =>
    exact Or.inr ⟨x,fun u => f (fun _ => u),fun v => e v _ (by simp [Select.get])⟩

private def cut (n : Nat) := if n = 0 then 0 else stop (7*n)

private theorem before {cs ds : List Bool} {n : Nat} {y : Row} {i : Int}
    (c : cs.length = 42*n) (d : ds.length = 42*n) (hi : i < cut n) :
    tape cs (tape (pad n) y) i = tape ds (tape (pad n) y) i := by
  by_cases zero : n = 0
  · simp only [zero,Nat.mul_zero,List.length_eq_zero_iff] at c d
    rw [c,d]
  rw [cut,if_neg zero] at hi
  apply separate (m:=7*n) (by omega) (by omega) _ i hi
  have near := extend (pad n) (x:=y) (y:=ground) (n:=0) (by intro j lo hj; omega)
  rw [pad,clock_length] at near
  intro j lo hj
  rw [pad,near _ (by unfold delays; rw [if_neg zero]; omega) hj]
  exact (clock_tape _ j hj).symm

private theorem later (v w : α → Bool) (n : Nat) (qs : List (Select α)) :
    Pins (tape (compile v n qs) ground) (23 * (pad n).length)
      (tape (compile w n qs) ground) := by
  cases qs with
  | nil => exact fun _ _ _ => rfl
  | cons q qs =>
    rw [compile,compile,tape_append,tape_append (pad n),tape_append,tape_append (pad n)]
    exact extend (pad n) (n:=0) (by intro j lo hj; omega)

/-- At a position beyond the previous buffer, the previous choices
are immaterial. In the interval before the next buffer, later choices
are immaterial too. -/
private theorem single_site (n : Nat) (qs : List (Select α))
    (prior : (α → Bool) → List Bool) (width : ∀ v, (prior v).length = 42*n)
    (i : Int) (hi : i < cut n) :
    Literal (fun v => tape (prior v ++ compile v n qs) ground i) := by
  induction qs generalizing prior n with
  | nil =>
    refine Or.inl ⟨ground i,?_⟩
    intro v
    simp only [compile,List.append_nil]
    by_cases z : n = 0
    · have a := width v
      simp only [z,Nat.mul_zero,List.length_eq_zero_iff] at a
      rw [a];rfl
    rw [cut,if_neg z] at hi
    exact exterior (m:=7*n) (by rw [width];omega) i hi
  | cons q qs ih =>
    let more := fun v => prior v ++ pad n ++ (q.get v).val
    have len (v : α → Bool) : (more v).length = 42*next n := by
      rw [show more v = _ by rfl,List.length_append,List.length_append,width,
        pad,clock_length,(q.get v).property]
      unfold next
      omega
    by_cases early : i < cut (next n)
    · simpa only [compile,more,List.append_assoc] using ih (next n) more len early
    apply one_slot (q:=q)
    intro v w same
    simp only [compile,List.append_assoc,tape_append]
    rw [before (y:=tape (q.get v).val (tape (compile v (next n) qs) ground))
      (width v) (width w) hi,same]
    have suffix := extend (more w) (later v w (next n) qs)
    rw [len,pad,clock_length] at suffix
    simp only [more,tape_append] at suffix
    apply suffix i _ (by unfold cut stop at hi; split at hi <;> omega)
    unfold cut stop at early
    unfold delays
    split at early <;> split <;> omega

def start (v : α → Bool) (qs : List (Select α)) (s : State) :=
  seed (compile v 0 qs) s

theorem literal (qs : List (Select α)) (s : State) (i : Int) :
    Literal (fun v => start v qs s i) := by
  by_cases lo : i < 0
  · simpa only [start,seed,if_pos lo,List.nil_append] using
      single_site 0 qs (fun _ => []) (fun _ => rfl) i lo
  exact Or.inl ⟨if i < 6 then (word s).testBit i.toNat else false,fun v => by simp only [start,seed,if_neg lo]⟩

theorem exteriors (v : α → Bool) (qs : List (Select α)) (s : State) (i : Int) :
    (i < stop (7*span 0 qs.length) → start v qs s i = ground i) ∧
      (6 ≤ i → start v qs s i = false) := by
  exact tails s (cs:=compile v 0 qs) (by have e := size 0 v qs; omega) i

theorem readout (v : α → Bool) (qs : List (Select α)) (s : State) (k : Nat) :
    let t := 42*span 0 qs.length + 7*k
    LeftEq (frame (start v qs s) t) ground ∧
      Has (frame (start v qs s) t) 0 6 (word (compute v qs s)) := by
  have h := return_data (compile v 0 qs) s k
  rw [logical,show (compile v 0 qs).length = 42*span 0 qs.length by
    have e := size 0 v qs;omega] at h
  exact h

end Rule30.Routing.Seven
