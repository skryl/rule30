import Rule30.BobbinLogicReturnComplexityCost

/-! A quadratic binary concatenation budget for the raw QBF reduction.
The numerical constants are conservative. Empty, low and high are
the only source terminals shared at the outset. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
set_option Elab.async false

variable {n : Nat} {u : Tape}

theorem Cheap.binary (a : Cheap n u) : Cost bits (30+n) (Energy.literal 0 u) := by
  have b : ∀ w ∈ digits.map (List.flatMap Gate.slot), Cost bits 5 w := by
    intro w h
    apply (slot w).raise
    simp only [digits,List.map_cons,List.map_nil,List.flatMap_nil,List.flatMap_singleton,
      List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have g := (a.images Gate.slot).rebase b
  rw [Energy.literal,show List.replicate (0 : Digit).val false=[] by rfl,List.append_nil]
  exact g

theorem bound (qs : List Bool) (e : Matrix) (d : Nat) :
    Cost bits ((size e+qs.length+1)*(6000*(2*qs.length+d+1))) (tape qs e d) := by
  let n := qs.length
  let B := 2*n+d+1
  have p := matrix_cost (n:=qs.length) (i:=d) (B:=B) e (by unfold B n; omega)
  have a := close_cost (k:=0) (i:=d) (B:=B) qs p (by unfold B n;omega)
  have c := starter_cost qs.length (B:=B) (by unfold B n;omega)
  have z0 := z (List.Subset.refl digits)
  have g := ((c.pair a).pair (c.inverse z0 (total qs d+1))).pair (spell [0])
  apply (Cheap.binary g).raise
  change _ ≤ (size e+qs.length+1)*(6000*B)
  rw [Nat.succ_mul (size e+qs.length),Nat.add_mul (size e) qs.length]
  simp only [total,List.length_cons,List.length_nil]
  rw [Nat.mul_left_comm (size e) 1000 B, Nat.mul_left_comm qs.length 4500 B,
      Nat.mul_left_comm qs.length 620 B,Nat.mul_left_comm (size e) 6000 B,
      Nat.mul_left_comm qs.length 6000 B]
  have : B=2*qs.length+d+1 := rfl
  omega

theorem height_bound (e : Matrix) : e.height≤size e := by
  induction e with
  | var | truth => exact Nat.zero_le _
  | neg _ ih => exact Nat.le_succ_of_le ih
  | meet _ _ ia ib => rw [Matrix.height,size]; omega

/-- A straight-line program with k concatenations has 2k references
and at most k+3 available nodes including binary terminals. -/
theorem Grows.length {α : Type} {s t : List (List α)} (h : Grows s n t) :
    t.length=s.length+n := by
  induction h with
  | refl => rfl
  | cat _ _ _ ih => rw [List.length_cons,ih]; omega

/-- The same actual word satisfies the grammar budget and binary query. -/
theorem reduction (qs : List Bool) (e : Matrix) :
    ∃ k t, Grows bits k t ∧
      k≤12000*(size e+qs.length+1)^2 ∧
      t.length=3+k ∧
      tape qs e (size e) ∈ t ∧
      third (sweepWord (tape qs e (size e)) (7*qs.length+size e+2))=some (eval qs e.eval) := by
  obtain ⟨k,t,g,l,p⟩ := bound qs e (size e)
  refine ⟨k,t,g,Nat.le_trans l ?_,g.length,p,result _ _ _ (height_bound e)⟩
  rw [Nat.pow_two,Nat.mul_left_comm 12000]
  exact Nat.mul_le_mul_left _ (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Grammar
