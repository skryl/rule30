import Rule30.DoubleGuardSlot

/-!
Program a finite sequence of stationary marker events. The terminal
row is at offset zero. Earlier rows are at positive offsets, one
checkpoint every 64 ticks, with an initial quiet margin of 79 ticks.
The word at the far end remains available after the entire program.
-/
namespace Rule30.Double

open Guard

def program (x : Nat) : Nat → (Nat → Fin 4) → Nat
  | 0, tag => slot x 67 (tag 0)
  | n+1, tag => slot (program x n (fun j => tag (j+1))) 51 (tag 0)

def scheduled (n : Nat) (tag : Nat → Fin 4) (d : Nat) :=
  if d%64=0 ∧ d/64≤n then (tag (d/64)).val else 0

theorem program_top (x n : Nat) (tag : Nat → Fin 4) :
    program x n tag >>> (80+64*n) = power (80+64*n) x := by
  symm
  induction n generalizing tag with
  | zero => exact slot_span x 67 (tag 0)
  | succ n ih =>
    rw [show 80+64*(n+1)=80+64*n+64 by omega]
    have a : Span x (program x n (fun j => tag (j+1))) (80+64*n) := ih _
    exact a.add (slot_span _ 51 (tag 0))

private theorem here {d n : Nat} (tag : Nat → Fin 4) (h : d<64 ∨ n=0) :
    scheduled n tag d = if d=0 then (tag 0).val else 0 := by
  unfold scheduled
  by_cases z : d=0
  · simp [z]
  · rw [if_neg z,if_neg (by omega)]

private theorem earlier {d : Nat} (n : Nat) (tag : Nat → Fin 4) (h : 64≤d) :
    scheduled (n+1) tag d = scheduled n (fun j => tag (j+1)) (d-64) := by
  simp only [scheduled]
  rw [show (d-64)%64=d%64 by omega, show (d-64)/64+1=d/64 by omega]
  split <;> split <;> first | rfl | omega

/-- At every offset of the program, the marker fires exactly on the
prescribed nonzero tags. A hit also carries the two active-low bits. -/
theorem program_read (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d < 80+64*n) (h : power d q = program x n tag >>> d) :
    observe q = scheduled n tag d ∧ (q%512=167 ↔ scheduled n tag d ≠ 0) := by
  change Match q (scheduled n tag d)
  induction n generalizing d tag with
  | zero =>
    rw [here tag (Or.inr rfl)]
    exact slot_read (x:=x) (p:=67) lt h
  | succ n ih =>
    let old := program x n (fun j => tag (j+1))
    by_cases near : d<64
    · rw [here tag (Or.inl near)]
      exact slot_read (x:=old) (p:=51) near h
    rw [earlier n tag (by omega)]
    have a : Span q (slot old 51 (tag 0)) (d-64+64) := by
      rw [show d-64+64=d by omega]
      exact h
    exact ih _ (by omega) (a.cut (slot_span old 51 (tag 0)))

end Rule30.Double
