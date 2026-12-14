import Rule30.NorSource

/-!
An earlier NOR result is written to a raw command address. At a
later NOR gate it is read from exactly that address, and the gate
interface recurs. A diagnostic flip of just the writer's output
flips the later answer without spoiling either input's alignment.
-/
namespace Rule30.NorSweep
open Counter Pulse Writeback BlockReturn

variable {j : Int} {s m t : Nat}

def changed (j : Int) (t : Nat) :=
  put (cell one t) j (!cell one t j)

theorem changed_right (j : Int) (t r : Nat) :
    Above (j+1) (cell (changed j t) r) (cell one (t+r)) := by
  rw [step_rows]
  exact Above.after (fun i hi => if_neg (by omega)) _

theorem changed_op (j : Int) (t r : Nat) :
    cell (changed j t) r j = !cell one (t+r) j := by
  rw [step_rows]
  apply (show ∀ a b : Bool, a ≠ b → a = !b by decide)
  apply live
  · simp [changed,put]
  exact fun i hi => if_neg (by omega)

private theorem trail (j : Int) (s m r : Nat) :
    cell (changed j (s+m)) r (j-1) =
      (cell one (s+m+r) (j-1) ^^ (parity j s m ^^ parity j s (m+r))) := by
  induction r with
  | zero => simp [changed,put,show j-1 ≠ j by omega]
  | succ r ih =>
    rw [← Nat.add_assoc (s+m),← Nat.add_assoc m,tick,tick one,parity,
      Int.sub_add_cancel,show j-1+2=j+1 by omega,ih,changed_op,
      changed_right j (s+m) r _ (Int.le_refl _),← Nat.add_assoc]
    exact (show ∀ a b c d e : Bool,
      ((a ^^ (b ^^ c)) ^^ ((!d) || e)) = ((a ^^ (d || e)) ^^ (b ^^ (c ^^ !e))) by decide)
        _ _ _ _ _

/-- Among at most 56 possible writers, a NOR produces each chosen
bit and is causally effective at *any* sufficiently late gate: the
transport may invert the bit, but preserves a single-site change.
No requirement on the later operand is needed here. -/
theorem causal {p s u : Nat} {c a : Bool} (hp : p ≤ 1) (hs : 168 ≤ s)
    (hu : s+56 ≤ u) (g : Gate (cell one u) (address p s) c a) (z : Bool) :
    let j := address p s
    ∃ t, s < t ∧ t ≤ s+56 ∧ Gate (cell one (t-1)) (j+1) (!z) false ∧
      cell one t j = z ∧ Gate (cell (changed j t) (u-t)) j (!c) a := by
  intro j
  obtain ⟨k,le,writer,out,h⟩ := source hp hs z (parity j s (u-s))
  let t := s+k+1
  have order : t ≤ u := by unfold t;omega
  refine ⟨t,by unfold t;omega,by unfold t;omega,writer,out,?_,?_,?_⟩
  · rw [show t=s+(k+1) by unfold t;omega,trail,
      show s+(k+1)+(u-(s+(k+1)))=u by omega,
      show k+1+(u-(s+(k+1)))=u-s by omega,show parity j s (k+1)=_ from h]
    simpa [j] using g.high
  · rw [changed_op,Nat.add_sub_of_le order,g.op]
  have eq := changed_right j t (u-t) _ (Int.le_refl _)
  rwa [Nat.add_sub_of_le order,g.data] at eq

namespace Schedule

variable {f : Family} {d n : Nat} (q : Schedule f d n)

/-- Ordinary run: a NOR writes 0 over 1. At all later selected
early visits the raw address holds the written bit and the answer
is 1. A single intervention at that writer's output changes the
command and answer at *all* these visits. No later edits occur. -/
theorem reuse (suff : 168 ≤ q.offset) (far : q.offset+56 ≤ q.early 0) :
    ∃ t, q.offset < t ∧ t ≤ q.offset+56 ∧
      Gate (cell one (t-1)) (q.loc+1) true false ∧ cell one t q.loc = false ∧
      ∀ k ≤ n,
        Gate (cell one (q.early k)) q.loc false false ∧
        cell one (q.early k+1) (q.loc-1) = true ∧
        Gate (cell (changed q.loc t) (q.early k-t)) q.loc true false ∧
        cell (changed q.loc t) (q.early k-t+1) (q.loc-1) = false := by
  have hp : f.parity ≤ 1 := by rw [← f.aligned 0];omega
  obtain ⟨t,lo,hi,writer,out,first⟩ := causal hp suff far (q.first_gate _ (Nat.zero_le _)) false
  refine ⟨t,lo,hi,writer,out,?_⟩
  intro k hk
  have rt := q.return_early (Nat.zero_le _) hk
  let y := cell (changed q.loc t) (q.early 0-t)
  have high : Above (left q.loc d + ↑(width d)) y (cell one (q.early 0)) := by
    rw [width_end]
    intro i hi'
    have eq := changed_right q.loc t (q.early 0-t) i (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at eq
  have each (i : Int) (a : q.loc-1 ≤ i) (b : i ≤ q.loc+1) :
      cell (changed q.loc t) (q.early k-t) i = y i := by
    have h := rt.same y high i (by unfold left;omega) (by rw [width_end];omega)
    have := rt.order
    unfold y at h
    rwa [← step_rows,show q.early 0-t+(q.early k-q.early 0) = q.early k-t by omega] at h
  have g : Gate (cell (changed q.loc t) (q.early k-t)) q.loc true false :=
    ⟨(each _ (by omega) (by omega)).trans first.high,
     (each _ (by omega) (by omega)).trans first.op,
     (each _ (by omega) (by omega)).trans first.data⟩
  exact ⟨q.first_gate _ hk,(q.alternates _ hk).2.1,g,by rw [step_rows,g.result];rfl⟩

end Schedule

/-- Every width, visit count and minimum delay are available on
the *same* single-site orbit. -/
theorem coverage (d n lower gap : Nat) :
    ∃ f : Family, ∃ q : Schedule f d n,
      168+lower ≤ q.offset ∧ q.offset+56+gap ≤ q.early 0 := by
  obtain ⟨f⟩ := families
  let r := 112+2*gap
  let g : Family := ⟨f.parity,fun k => f.index (k+r),fun _ => f.aligned _,
    fun {_ _} e => f.spaced (Nat.add_lt_add_right e _)⟩
  obtain ⟨q,big⟩ := g.recurs d n (168+lower)
  refine ⟨g,q,big,?_⟩
  have inc (k : Nat) : k ≤ tap (f.index k) := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.lt_of_le_of_lt ih (increasing (f.order (Nat.lt_succ_self _)))
  have enough : q.aIndex 0+r ≤ tap (g.index (q.aIndex 0)) := inc _
  unfold Schedule.early Family.time visit
  unfold r at enough
  omega

end Rule30.NorSweep
